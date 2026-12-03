import Dec03.CertifiedCutBank
import Dec03.ActualWSelectedBlock000
import Dec03.ActualWSelectedBlock001
import Dec03.ActualWSelectedBlock002
import Dec03.ActualWSelectedBlock003
import Dec03.ActualWSelectedBlock004
import Dec03.ActualWSelectedBlock005
import Dec03.ActualWSelectedBlock006
import Dec03.ActualWSelectedBlock007
import Dec03.ActualWSelectedBlock008
import Dec03.ActualWSelectedBlock009
import Dec03.ActualWSelectedBlock010
import Dec03.ActualWSelectedBlock011
import Dec03.ActualWSelectedBlock012
import Dec03.ActualWSelectedBlock013
open WormCoverage WormCoverage.TerminalCuts FifthStrict.TerminalCutArea
namespace FifthStrict.SelectedW
def certified : CertifiedCuts :=
  combine ⟨ActualWSelectedBlock000.cuts,ActualWSelectedBlock000.covers⟩ <|
  combine ⟨ActualWSelectedBlock001.cuts,ActualWSelectedBlock001.covers⟩ <|
  combine ⟨ActualWSelectedBlock002.cuts,ActualWSelectedBlock002.covers⟩ <|
  combine ⟨ActualWSelectedBlock003.cuts,ActualWSelectedBlock003.covers⟩ <|
  combine ⟨ActualWSelectedBlock004.cuts,ActualWSelectedBlock004.covers⟩ <|
  combine ⟨ActualWSelectedBlock005.cuts,ActualWSelectedBlock005.covers⟩ <|
  combine ⟨ActualWSelectedBlock006.cuts,ActualWSelectedBlock006.covers⟩ <|
  combine ⟨ActualWSelectedBlock007.cuts,ActualWSelectedBlock007.covers⟩ <|
  combine ⟨ActualWSelectedBlock008.cuts,ActualWSelectedBlock008.covers⟩ <|
  combine ⟨ActualWSelectedBlock009.cuts,ActualWSelectedBlock009.covers⟩ <|
  combine ⟨ActualWSelectedBlock010.cuts,ActualWSelectedBlock010.covers⟩ <|
  combine ⟨ActualWSelectedBlock011.cuts,ActualWSelectedBlock011.covers⟩ <|
  combine ⟨ActualWSelectedBlock012.cuts,ActualWSelectedBlock012.covers⟩ <|
  combine ⟨ActualWSelectedBlock013.cuts,ActualWSelectedBlock013.covers⟩ <|
  emptyCuts
theorem size : certified.cuts.length = 80 := by decide +kernel
theorem real (c : Cut) (found : containsCut certified c = true) : Strict c := matches_strict certified c found
#print axioms real
end FifthStrict.SelectedW
