import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0368
def c3627 : Cut := ⟨3627,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3627 : AnnotatedLeaf := [⟨⟨13776593680237332,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨149276673387515,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨36908230013387122,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7804436008936832,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13419057661979131,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t3627 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done .done) .done)
def c3633 : Cut := ⟨3633,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3633 : AnnotatedLeaf := [⟨⟨13776593680237332,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨149276673387515,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨36908230013387122,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7804436008936832,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13419057661979131,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t3633 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done .done) .done)
def c3709 : Cut := ⟨3709,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3709 : AnnotatedLeaf := [⟨⟨30553026926758187,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6298544632839135,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7940829721271972,[0, 9, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨17041386209287195,[0, 9, 6, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10223806547771445,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t3709 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c4261 : Cut := ⟨4261,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f4261 : AnnotatedLeaf := [⟨⟨21491182465843589,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13090179538392088,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20840212359865097,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5274900222842398,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11361119450984761,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4261 : CornerProof.Search := (.branch (2,1) (.branch (0,0) .done .done) .done)
def c4331 : Cut := ⟨4331,[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f4331 : AnnotatedLeaf := [⟨⟨3677330616862700,[8, 12, 2, 1, 11]⟩,.terminal⟩,⟨⟨7816426472446773,[4, 5, 0, 6, 10, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8530595051564200,[8, 12, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16953953271105216,[9, 0, 10, 1, 11, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35079288625949044,[9, 0, 6, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4331 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done .done))
def c4335 : Cut := ⟨4335,[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f4335 : AnnotatedLeaf := [⟨⟨7862814269184630,[8, 9, 1, 11]⟩,.terminal⟩,⟨⟨3613620030402938,[8, 9, 10, 1, 7]⟩,.terminal⟩,⟨⟨3364290018450195,[8, 5, 0, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨29674316231302465,[9, 0, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27542553488587706,[9, 6, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t4335 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done .done) .done)
def c4435 : Cut := ⟨4435,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f4435 : AnnotatedLeaf := [⟨⟨30086793715413925,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13073958148995052,[0, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨401363897267802,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17314932489794461,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11180545786456693,[0, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t4435 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
def c4468 : Cut := ⟨4468,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4468 : AnnotatedLeaf := [⟨⟨4460539234152528,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30638022204128276,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4796612898384069,[6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3636638108242413,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨28525781593020647,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t4468 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done .done) .done)
def cuts : List Cut := [c3627,c3633,c3709,c4261,c4331,c4335,c4435,c4468]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3627,t3627,c3627.box),(f3633,t3633,c3633.box),(f3709,t3709,c3709.box),(f4261,t4261,c4261.box),(f4331,t4331,c4331.box),(f4335,t4335,c4335.box),(f4435,t4435,c4435.box),(f4468,t4468,c4468.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3627 : FifthStrict.CornerKernel.rawCheck f3627 t3627 c3627.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3627 : StrictCut c3627 := physical c3627 f3627 t3627 check3627
theorem check3633 : FifthStrict.CornerKernel.rawCheck f3633 t3633 c3633.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3633 : StrictCut c3633 := physical c3633 f3633 t3633 check3633
theorem check3709 : FifthStrict.CornerKernel.rawCheck f3709 t3709 c3709.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3709 : StrictCut c3709 := physical c3709 f3709 t3709 check3709
theorem check4261 : FifthStrict.CornerKernel.rawCheck f4261 t4261 c4261.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4261 : StrictCut c4261 := physical c4261 f4261 t4261 check4261
theorem check4331 : FifthStrict.CornerKernel.rawCheck f4331 t4331 c4331.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4331 : StrictCut c4331 := physical c4331 f4331 t4331 check4331
theorem check4335 : FifthStrict.CornerKernel.rawCheck f4335 t4335 c4335.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4335 : StrictCut c4335 := physical c4335 f4335 t4335 check4335
theorem check4435 : FifthStrict.CornerKernel.rawCheck f4435 t4435 c4435.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4435 : StrictCut c4435 := physical c4435 f4435 t4435 check4435
theorem check4468 : FifthStrict.CornerKernel.rawCheck f4468 t4468 c4468.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4468 : StrictCut c4468 := physical c4468 f4468 t4468 check4468
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3627
  · exact area3633
  · exact area3709
  · exact area4261
  · exact area4331
  · exact area4335
  · exact area4435
  · exact area4468
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0368
