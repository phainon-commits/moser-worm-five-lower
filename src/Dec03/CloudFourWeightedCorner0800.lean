import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0800
def c17822 : Cut := ⟨17822,[(0,4716158501352293),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(385379145009586,2152720621883097)]⟩
def f17822 : AnnotatedLeaf := [⟨⟨19141201442093091,[4, 0, 6, 10, 1]⟩,.terminal⟩,⟨⟨52916392595834844,[8, 0, 2, 6, 10, 1, 7]⟩,.terminal⟩]
def t17822 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) (.branch (0,3) (.branch (1,0) .done .done) .done) .done)))
def c17930 : Cut := ⟨17930,[(9432317002704587,14148475504056880),(374934600857507334,396157314113592655),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f17930 : AnnotatedLeaf := [⟨⟨32234200954427854,[0, 9, 2, 10, 3, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39823393083500081,[0, 9, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t17930 : CornerProof.Search := (.branch (0,1) .done (.branch (0,3) (.branch (2,3) (.branch (2,0) (.branch (0,0) .done .done) .done) .done) .done))
def c18163 : Cut := ⟨18163,[(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12129227102407250),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f18163 : AnnotatedLeaf := [⟨⟨37801644848943480,[4, 7, 0, 8, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34255949188984455,[2, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t18163 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,0) (.branch (0,0) .done .done) .done)) .done))
def c18731 : Cut := ⟨18731,[(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f18731 : AnnotatedLeaf := [⟨⟨38288834168569255,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨33768759869358680,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t18731 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)) .done)
def c18930 : Cut := ⟨18930,[(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18930 : AnnotatedLeaf := [⟨⟨8456098452083276,[0, 6, 2, 7, 10, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨63601495585844659,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t18930 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) .done .done)))) .done)
def c19242 : Cut := ⟨19242,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f19242 : AnnotatedLeaf := [⟨⟨32778347550742562,[0, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39279246487185373,[9, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t19242 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (0,1) (.branch (0,0) .done (.branch (2,3) .done .done)) .done)) .done)
def c19282 : Cut := ⟨19282,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,0),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]⟩
def f19282 : AnnotatedLeaf := [⟨⟨30391386497674206,[2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨41666207540253729,[0, 2, 7, 10, 1, 4]⟩,.terminal⟩]
def t19282 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,3) .done (.branch (1,1) .done .done)))) .done)
def c19362 : Cut := ⟨19362,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f19362 : AnnotatedLeaf := [⟨⟨44472780932164806,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27584813105763129,[2, 7, 1, 11, 5, 4, 12, 0, 6]⟩,(.cut 1 6 true (.side 1 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def t19362 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (2,1) (.branch (1,0) .done .done) .done) .done) .done))
def cuts : List Cut := [c17822,c17930,c18163,c18731,c18930,c19242,c19282,c19362]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17822,t17822,c17822.box),(f17930,t17930,c17930.box),(f18163,t18163,c18163.box),(f18731,t18731,c18731.box),(f18930,t18930,c18930.box),(f19242,t19242,c19242.box),(f19282,t19282,c19282.box),(f19362,t19362,c19362.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17822 : FifthStrict.CornerKernel.rawCheck f17822 t17822 c17822.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17822 : StrictCut c17822 := physical c17822 f17822 t17822 check17822
theorem check17930 : FifthStrict.CornerKernel.rawCheck f17930 t17930 c17930.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17930 : StrictCut c17930 := physical c17930 f17930 t17930 check17930
theorem check18163 : FifthStrict.CornerKernel.rawCheck f18163 t18163 c18163.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18163 : StrictCut c18163 := physical c18163 f18163 t18163 check18163
theorem check18731 : FifthStrict.CornerKernel.rawCheck f18731 t18731 c18731.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18731 : StrictCut c18731 := physical c18731 f18731 t18731 check18731
theorem check18930 : FifthStrict.CornerKernel.rawCheck f18930 t18930 c18930.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18930 : StrictCut c18930 := physical c18930 f18930 t18930 check18930
theorem check19242 : FifthStrict.CornerKernel.rawCheck f19242 t19242 c19242.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19242 : StrictCut c19242 := physical c19242 f19242 t19242 check19242
theorem check19282 : FifthStrict.CornerKernel.rawCheck f19282 t19282 c19282.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19282 : StrictCut c19282 := physical c19282 f19282 t19282 check19282
theorem check19362 : FifthStrict.CornerKernel.rawCheck f19362 t19362 c19362.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19362 : StrictCut c19362 := physical c19362 f19362 t19362 check19362
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17822
  · exact area17930
  · exact area18163
  · exact area18731
  · exact area18930
  · exact area19242
  · exact area19282
  · exact area19362
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0800
