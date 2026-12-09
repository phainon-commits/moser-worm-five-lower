import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryFloor0282
def c23707 : Cut := ⟨23707,[(61887292611862537,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,6189958033024885),(15978218661056259,16318180760227669),(-6727251943384680,-6458161865649292),(5099431487571146,5439393586742556),(-9418152720738551,-9149062643003164),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def f23707 : AnnotatedLeaf := [⟨⟨13148016216314112,[12, 0, 9, 8, 2, 5, 10, 1, 11, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14754291115078144,[7, 12, 0, 8, 2, 5, 10, 1]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1265400762978816,[12, 0, 9, 8, 2, 5, 1, 7]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16390382176195584,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨733456435974656,[2, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9310396880862208,[12, 0, 9, 5, 1, 3, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2370702729990144,[1, 3, 7, 12, 0, 9, 8, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1191848500189184,[1, 7, 12, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12893099220345088,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t23707 : CornerProof.Search := .done
def cuts : List Cut := [c23707]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f23707,t23707,c23707.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check23707 : FifthStrict.CornerKernel.rawCheck f23707 t23707 c23707.box = true := check_of_batch batchCheckOK 0 rfl
theorem area23707 : StrictCut c23707 := physical c23707 f23707 t23707 check23707
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact area23707
#print axioms covers
end FifthStrict.CloudFourPrimaryFloor0282
