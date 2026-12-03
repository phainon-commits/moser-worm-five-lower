import Dec03.SelectedWBank
import Dec03.TerminalIntegerCutBlock0113
import Late369Cut37728
import Late369Cut37735

open WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea

namespace FifthStrict.SelectedWAll
set_option maxRecDepth 65536
set_option maxHeartbeats 0

abbrev cut37728 : Cut := TerminalIntegerCutBlock0113.catalog[415]'(by decide +kernel)
abbrev cut37735 : Cut := TerminalIntegerCutBlock0113.catalog[422]'(by decide +kernel)

theorem registered37728 : cut37728 = ⟨37728, Late369Cut37728.boxWhole⟩ := rfl
theorem registered37735 : cut37735 = ⟨37735, Late369Cut37735.boxWhole⟩ := rfl

theorem strict37728 : Strict cut37728 := by
  rw [registered37728]
  exact Late369Cut37728.areaWhole

theorem strict37735 : Strict cut37735 := by
  rw [registered37735]
  exact Late369Cut37735.areaWhole

def special : CertifiedCuts :=
  ⟨[cut37728,cut37735],
    List.forall_mem_cons.mpr ⟨strict37728,List.forall_mem_cons.mpr ⟨strict37735,by simp⟩⟩⟩

def certified : CertifiedCuts := combine FifthStrict.SelectedW.certified special

theorem size : certified.cuts.length = 82 := by decide +kernel
theorem distinct_ids : (certified.cuts.map Cut.id).Nodup := by decide +kernel

theorem real (c : Cut) (found : containsCut certified c = true) : Strict c :=
  matches_strict certified c found

theorem swap_rejected :
    containsCut certified ⟨37728, Late369Cut37735.boxWhole⟩ = false ∧
    containsCut certified ⟨37735, Late369Cut37728.boxWhole⟩ = false := by decide +kernel

#print axioms real
#print axioms distinct_ids
#print axioms swap_rejected
end FifthStrict.SelectedWAll
