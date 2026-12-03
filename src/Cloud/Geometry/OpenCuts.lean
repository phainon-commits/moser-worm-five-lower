import Dec03.TerminalCutArea
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace FifthStrict.CloudGeometry
def Sound (xs : List Cut) : Prop := ∀ c ∈ xs, Strict c
theorem nil_ok : Sound [] := by simp [Sound]
theorem cons_ok {c : Cut} {cs : List Cut} (one : Strict c) (tail : Sound cs) : Sound (c::cs) := by
  intro x hx
  rcases List.mem_cons.mp hx with eq | mem
  · subst x; exact one
  · exact tail x mem
theorem append_ok {a b : List Cut} (ha : Sound a) (hb : Sound b) : Sound (a++b) :=
  fun c h => (List.mem_append.mp h).elim (ha c) (hb c)
structure OpenCuts : Prop where
end FifthStrict.CloudGeometry
