import Dec03.TerminalCutArea
open MoserWorm WormCoverage WormCoverage.TerminalCuts
namespace FifthStrict.TerminalCutArea

structure CertifiedCuts where
  cuts : List Cut
  bounds : ∀ c ∈ cuts, Strict c

def emptyCuts : CertifiedCuts := ⟨[], by simp⟩
def combine (a b : CertifiedCuts) : CertifiedCuts := ⟨a.cuts++b.cuts,by
  intro c h
  rcases List.mem_append.mp h with ha|hb
  · exact a.bounds c ha
  · exact b.bounds c hb⟩

def containsCut (a : CertifiedCuts) (c : Cut) : Bool :=
  a.cuts.any fun k => decide (k.id = c.id ∧ k.box = c.box)

theorem matches_strict (a : CertifiedCuts) (c : Cut) (found : containsCut a c = true) : Strict c := by
  obtain ⟨k,mem,checked⟩ := List.any_eq_true.mp found
  obtain ⟨_,hb⟩ := of_decide_eq_true checked
  intro p w inside
  exact a.bounds k mem p w (hb.symm ▸ inside)
#print axioms matches_strict
end FifthStrict.TerminalCutArea
