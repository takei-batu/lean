import MathProject.ProofTheory.Adjoint.ADJE
import MathProject.ProofTheory.Adjoint.Split
-- ↓ コンパイラ全体（import Lean）ではなく、必要なパーサーとマクロ機能だけをピンポイントでインポート
import Lean.Parser.Term
import Lean.Elab.Macro
open Lean Parser.Term

-- 1. 新しい構文 `multicut_match` を定義
syntax (name := multicutMatch) "multicut_match " matchDiscr,* " with " matchAlts : term

-- 2. 矛盾ケースの構文配列を取り出すヘルパー
def mismatchAltsList : MacroM (Array Syntax) := do
  let dummy ← `(
    match () with
    -- Plus_L (.head) mismatches
    | n+1, Top_R,        Plus_L (ext := .head) _ _
    | n+1, Tensor_R _ _, Plus_L (ext := .head) _ _
    | n+1, One_R,        Plus_L (ext := .head) _ _
    | n+1, With_R _ _,   Plus_L (ext := .head) _ _
    | n+1, Imp_R _,      Plus_L (ext := .head) _ _
    | n+1, Up_R _,       Plus_L (ext := .head) _ _
    | n+1, Down_R _ _,   Plus_L (ext := .head) _ _
    -- Zero_L (.head) mismatches
    | n+1, Plus_R_1 _,   Zero_L (ext := .head)
    | n+1, Plus_R_2 _,   Zero_L (ext := .head)
    | n+1, Top_R,        Zero_L (ext := .head)
    | n+1, Tensor_R _ _, Zero_L (ext := .head)
    | n+1, One_R,        Zero_L (ext := .head)
    | n+1, With_R _ _,   Zero_L (ext := .head)
    | n+1, Imp_R _,      Zero_L (ext := .head)
    | n+1, Up_R _,       Zero_L (ext := .head)
    | n+1, Down_R _ _,   Zero_L (ext := .head)
    -- With_L_1 (.head) mismatches
    | n+1, Plus_R_1 _,   With_L_1 (ext := .head) _
    | n+1, Plus_R_2 _,   With_L_1 (ext := .head) _
    | n+1, Top_R,        With_L_1 (ext := .head) _
    | n+1, Tensor_R _ _, With_L_1 (ext := .head) _
    | n+1, One_R,        With_L_1 (ext := .head) _
    | n+1, Imp_R _,      With_L_1 (ext := .head) _
    | n+1, Up_R _,       With_L_1 (ext := .head) _
    | n+1, Down_R _ _,   With_L_1 (ext := .head) _
    -- With_L_2 (.head) mismatches
    | n+1, Plus_R_1 _,   With_L_2 (ext := .head) _
    | n+1, Plus_R_2 _,   With_L_2 (ext := .head) _
    | n+1, Top_R,        With_L_2 (ext := .head) _
    | n+1, Tensor_R _ _, With_L_2 (ext := .head) _
    | n+1, One_R,        With_L_2 (ext := .head) _
    | n+1, Imp_R _,      With_L_2 (ext := .head) _
    | n+1, Up_R _,       With_L_2 (ext := .head) _
    | n+1, Down_R _ _,   With_L_2 (ext := .head) _
    -- Tensor_L (.head) mismatches
    | n+1, Plus_R_1 _,   Tensor_L (ext := .head) _
    | n+1, Plus_R_2 _,   Tensor_L (ext := .head) _
    | n+1, Top_R,        Tensor_L (ext := .head) _
    | n+1, One_R,        Tensor_L (ext := .head) _
    | n+1, With_R _ _,   Tensor_L (ext := .head) _
    | n+1, Imp_R _,      Tensor_L (ext := .head) _
    | n+1, Up_R _,       Tensor_L (ext := .head) _
    | n+1, Down_R _ _,   Tensor_L (ext := .head) _
    -- One_L (.head) mismatches
    | n+1, Plus_R_1 _,   One_L (ext := .head) _
    | n+1, Plus_R_2 _,   One_L (ext := .head) _
    | n+1, Top_R,        One_L (ext := .head) _
    | n+1, Tensor_R _ _, One_L (ext := .head) _
    | n+1, With_R _ _,   One_L (ext := .head) _
    | n+1, Imp_R _,      One_L (ext := .head) _
    | n+1, Up_R _,       One_L (ext := .head) _
    | n+1, Down_R _ _,   One_L (ext := .head) _
    -- Imp_L (.head) mismatches
    | n+1, Plus_R_1 _,   Imp_L (ext := .head) _ _ _
    | n+1, Plus_R_2 _,   Imp_L (ext := .head) _ _ _
    | n+1, Top_R,        Imp_L (ext := .head) _ _ _
    | n+1, Tensor_R _ _, Imp_L (ext := .head) _ _ _
    | n+1, One_R,        Imp_L (ext := .head) _ _ _
    | n+1, With_R _ _,   Imp_L (ext := .head) _ _ _
    | n+1, Up_R _,       Imp_L (ext := .head) _ _ _
    | n+1, Down_R _ _,   Imp_L (ext := .head) _ _ _
    -- Up_L (.head) mismatches
    | n+1, Plus_R_1 _,   Up_L (ext := .head) _ _
    | n+1, Plus_R_2 _,   Up_L (ext := .head) _ _
    | n+1, Top_R,        Up_L (ext := .head) _ _
    | n+1, Tensor_R _ _, Up_L (ext := .head) _ _
    | n+1, One_R,        Up_L (ext := .head) _ _
    | n+1, With_R _ _,   Up_L (ext := .head) _ _
    | n+1, Imp_R _,      Up_L (ext := .head) _ _
    | n+1, Down_R _ _,   Up_L (ext := .head) _ _
    -- Down_L (.head) mismatches
    | n+1, Plus_R_1 _,   Down_L (ext := .head) _
    | n+1, Plus_R_2 _,   Down_L (ext := .head) _
    | n+1, Top_R,        Down_L (ext := .head) _
    | n+1, Tensor_R _ _, Down_L (ext := .head) _
    | n+1, One_R,        Down_L (ext := .head) _
    | n+1, With_R _ _,   Down_L (ext := .head) _
    | n+1, Imp_R _,      Down_L (ext := .head) _
    | n+1, Up_R _,       Down_L (ext := .head) _ => by
      simp only [cons_n] at ctx
      injection ctx with head_eq
      cases head_eq
  )
  -- dummy の matchAlts ノードから枝配列を取得
  return dummy.raw[4][0].getArgs

-- 3. マクロ展開器：ユーザーの枝と矛盾ケースの枝を結合して match を出力
@[macro multicutMatch]
def expandMulticutMatch : Macro := fun stx => do
  if stx.getKind == ``multicutMatch then
    let discrs := stx[1]
    let alts := stx[3]
    let userArgs := alts[0].getArgs
    let mismatchArgs ← mismatchAltsList
    let combinedArgs := userArgs ++ mismatchArgs
    let combinedAlts : Syntax :=
      Syntax.node SourceInfo.none ``Lean.Parser.Term.matchAlts #[
        Syntax.node SourceInfo.none nullKind combinedArgs
      ]
    return Syntax.node SourceInfo.none ``Lean.Parser.Term.match #[
      mkAtom "match",
      discrs,
      mkNullNode,
      mkAtom "with",
      combinedAlts
    ]
  else
    Macro.throwUnsupported
