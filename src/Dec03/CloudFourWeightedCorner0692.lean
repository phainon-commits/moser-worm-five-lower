import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0692
def c33462 : Cut := ⟨33462,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f33462 : AnnotatedLeaf := [⟨⟨23687256947837913,[4, 2, 7, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31680487239672242,[4, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16689849850417780,[4, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t33462 : CornerProof.Search := (.branch (0,0) .done (.branch (1,1) (.branch (1,0) (.branch (0,1) .done .done) .done) .done))
def c33504 : Cut := ⟨33504,[(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17338067057741901,-16998104958570491),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2374370501719703)]⟩
def f33504 : AnnotatedLeaf := [⟨⟨47668944658996233,[4, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12622272254470110,[4, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11766377124461591,[4, 6, 2, 10, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t33504 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,3) (.branch (0,0) .done .done) .done)) .done)
def c33565 : Cut := ⟨33565,[(66026219018932111,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-3767261088295421,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f33565 : AnnotatedLeaf := [⟨⟨2697299278228956,[9, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32890643074930635,[9, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨36469651684768344,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩]
def t33565 : CornerProof.Search := (.branch (1,1) (.branch (2,0) .done (.branch (0,1) .done (.branch (2,3) .done .done))) .done)
def c33671 : Cut := ⟨33671,[(66026219018932111,75458536021636699),(341331971535372243,342216251254375798),(0,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(0,679924198342819),(-2152720621883098,0)]⟩
def f33671 : AnnotatedLeaf := [⟨⟨872922195364493,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨23714420234519271,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨47470251608044170,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t33671 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done)
def c33732 : Cut := ⟨33732,[(66026219018932111,70742377520284405),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33732 : AnnotatedLeaf := [⟨⟨18509508904247566,[6, 2, 7, 10, 11, 0]⟩,.terminal⟩,⟨⟨38208349294793404,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15339735838886965,[0, 6, 2, 7, 10, 1]⟩,.terminal⟩]
def t33732 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done)
def c33809 : Cut := ⟨33809,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f33809 : AnnotatedLeaf := [⟨⟨17067262036290007,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4565868557546341,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨50424463444091587,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t33809 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done)))
def c34265 : Cut := ⟨34265,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-6996342021120067,-6458161865649292),(0,5439393586742556),(0,2152720621883097)]⟩
def f34265 : AnnotatedLeaf := [⟨⟨19795093627625009,[0, 5, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11979197354955166,[0, 5, 1, 4, 12]⟩,.terminal⟩,⟨⟨40283303055347760,[2, 10, 11, 7, 12, 0]⟩,.terminal⟩]
def t34265 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (2,0) (.branch (0,3) .done .done) .done) .done))
def c34435 : Cut := ⟨34435,[(58362461454234633,58951981266903670),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f34435 : AnnotatedLeaf := [⟨⟨15342058831603560,[0, 7, 2, 8, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24952525993012341,[0, 2, 8, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31763009213312033,[2, 10, 11, 4, 6, 0, 9]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩]
def t34435 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (2,1) (.branch (0,0) .done .done) .done) .done) .done)
def cuts : List Cut := [c33462,c33504,c33565,c33671,c33732,c33809,c34265,c34435]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33462,t33462,c33462.box),(f33504,t33504,c33504.box),(f33565,t33565,c33565.box),(f33671,t33671,c33671.box),(f33732,t33732,c33732.box),(f33809,t33809,c33809.box),(f34265,t34265,c34265.box),(f34435,t34435,c34435.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33462 : FifthStrict.CornerKernel.rawCheck f33462 t33462 c33462.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33462 : StrictCut c33462 := physical c33462 f33462 t33462 check33462
theorem check33504 : FifthStrict.CornerKernel.rawCheck f33504 t33504 c33504.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33504 : StrictCut c33504 := physical c33504 f33504 t33504 check33504
theorem check33565 : FifthStrict.CornerKernel.rawCheck f33565 t33565 c33565.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33565 : StrictCut c33565 := physical c33565 f33565 t33565 check33565
theorem check33671 : FifthStrict.CornerKernel.rawCheck f33671 t33671 c33671.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33671 : StrictCut c33671 := physical c33671 f33671 t33671 check33671
theorem check33732 : FifthStrict.CornerKernel.rawCheck f33732 t33732 c33732.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33732 : StrictCut c33732 := physical c33732 f33732 t33732 check33732
theorem check33809 : FifthStrict.CornerKernel.rawCheck f33809 t33809 c33809.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33809 : StrictCut c33809 := physical c33809 f33809 t33809 check33809
theorem check34265 : FifthStrict.CornerKernel.rawCheck f34265 t34265 c34265.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34265 : StrictCut c34265 := physical c34265 f34265 t34265 check34265
theorem check34435 : FifthStrict.CornerKernel.rawCheck f34435 t34435 c34435.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34435 : StrictCut c34435 := physical c34435 f34435 t34435 check34435
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33462
  · exact area33504
  · exact area33565
  · exact area33671
  · exact area33732
  · exact area33809
  · exact area34265
  · exact area34435
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0692
