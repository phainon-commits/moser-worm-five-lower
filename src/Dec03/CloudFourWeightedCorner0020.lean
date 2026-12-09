import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0020
def c21271 : Cut := ⟨21271,[(0,4716158501352293),(120262041784483484,123799160660497704),(0,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]⟩
def f21271 : AnnotatedLeaf := [⟨⟨47888546589952688,[0, 8, 5, 3, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨24169047447975247,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩]
def t21271 : CornerProof.Search := (.branch (1,3) .done .done)
def c21291 : Cut := ⟨21291,[(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]⟩
def f21291 : AnnotatedLeaf := [⟨⟨40957356739518708,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨31100237298409227,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t21291 : CornerProof.Search := (.branch (2,1) .done .done)
def c21338 : Cut := ⟨21338,[(4716158501352293,9432317002704587),(120262041784483484,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(0,8159090380113834),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f21338 : AnnotatedLeaf := [⟨⟨27052202065562764,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨45005391972365171,[0, 9, 2, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t21338 : CornerProof.Search := (.branch (0,1) .done .done)
def c21425 : Cut := ⟨21425,[(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,11190795835093401),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]⟩
def f21425 : AnnotatedLeaf := [⟨⟨37762063540480852,[0, 8, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨34295530497447083,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t21425 : CornerProof.Search := (.branch (1,1) .done .done)
def c21449 : Cut := ⟨21449,[(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]⟩
def f21449 : AnnotatedLeaf := [⟨⟨5748140489299123,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨66309453548628812,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t21449 : CornerProof.Search := (.branch (2,1) .done .done)
def c21781 : Cut := ⟨21781,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(212227132560853208,219301370312881648),(-12238635570170754,-10878787173485114),(0,538180155470774),(-13598483966856393,-10878787173485114),(-3790155227073151,0),(-5439393586742557,0),(684985253532065,4305441243766194)]⟩
def f21781 : AnnotatedLeaf := [⟨⟨40632613555488879,[0, 6, 2, 7, 12, 1, 3, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31424980482439056,[0, 2, 12, 1, 3, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t21781 : CornerProof.Search := (.branch (2,1) .done .done)
def c21816 : Cut := ⟨21816,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]⟩
def f21816 : AnnotatedLeaf := [⟨⟨29262744078802498,[9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42794849959125437,[9, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t21816 : CornerProof.Search := (.branch (2,0) .done .done)
def c21853 : Cut := ⟨21853,[(73100456770960552,74279496396298625),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(-17678029156913310,-16998104958570491),(-9149062643003164,-8610882487532389),(-17678029156913310,-16998104958570491),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f21853 : AnnotatedLeaf := [⟨⟨60282422067941233,[4, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11775171969986702,[4, 0, 9, 6, 2, 1, 11]⟩,(.rotate 4 .terminal)⟩]
def t21853 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c21271,c21291,c21338,c21425,c21449,c21781,c21816,c21853]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21271,t21271,c21271.box),(f21291,t21291,c21291.box),(f21338,t21338,c21338.box),(f21425,t21425,c21425.box),(f21449,t21449,c21449.box),(f21781,t21781,c21781.box),(f21816,t21816,c21816.box),(f21853,t21853,c21853.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21271 : FifthStrict.CornerKernel.rawCheck f21271 t21271 c21271.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21271 : StrictCut c21271 := physical c21271 f21271 t21271 check21271
theorem check21291 : FifthStrict.CornerKernel.rawCheck f21291 t21291 c21291.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21291 : StrictCut c21291 := physical c21291 f21291 t21291 check21291
theorem check21338 : FifthStrict.CornerKernel.rawCheck f21338 t21338 c21338.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21338 : StrictCut c21338 := physical c21338 f21338 t21338 check21338
theorem check21425 : FifthStrict.CornerKernel.rawCheck f21425 t21425 c21425.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21425 : StrictCut c21425 := physical c21425 f21425 t21425 check21425
theorem check21449 : FifthStrict.CornerKernel.rawCheck f21449 t21449 c21449.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21449 : StrictCut c21449 := physical c21449 f21449 t21449 check21449
theorem check21781 : FifthStrict.CornerKernel.rawCheck f21781 t21781 c21781.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21781 : StrictCut c21781 := physical c21781 f21781 t21781 check21781
theorem check21816 : FifthStrict.CornerKernel.rawCheck f21816 t21816 c21816.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21816 : StrictCut c21816 := physical c21816 f21816 t21816 check21816
theorem check21853 : FifthStrict.CornerKernel.rawCheck f21853 t21853 c21853.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21853 : StrictCut c21853 := physical c21853 f21853 t21853 check21853
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21271
  · exact area21291
  · exact area21338
  · exact area21425
  · exact area21449
  · exact area21781
  · exact area21816
  · exact area21853
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0020
