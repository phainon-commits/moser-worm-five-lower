import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0392
def c26190 : Cut := ⟨26190,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f26190 : AnnotatedLeaf := [⟨⟨1939029285196168,[0, 9, 5, 1, 3, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2518627712794780,[0, 2, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1559962457860964,[2, 10, 1, 7, 0]⟩,.terminal⟩,⟨⟨9107023296785689,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨56932951285290332,[0, 2, 1, 3, 4]⟩,.terminal⟩]
def t26190 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done .done) .done)
def c26191 : Cut := ⟨26191,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f26191 : AnnotatedLeaf := [⟨⟨1939029285196168,[0, 9, 5, 1, 3, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2518627712794780,[0, 2, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1559962457860964,[2, 10, 1, 7, 0]⟩,.terminal⟩,⟨⟨9107023296785689,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨56932951285290332,[0, 2, 1, 3, 4]⟩,.terminal⟩]
def t26191 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done .done) .done)
def c26261 : Cut := ⟨26261,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]⟩
def f26261 : AnnotatedLeaf := [⟨⟨11194944118724570,[0, 2, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18282934824607189,[0, 5, 12, 1, 3, 7, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12832029532813915,[0, 2, 12, 1, 4, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1650250336520074,[0, 11, 5, 12, 1, 3, 4]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨28097435225262185,[0, 11, 5, 1, 7, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t26261 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c26402 : Cut := ⟨26402,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(0,4305441243766194),(-8159090380113836,-2719696793371279),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f26402 : AnnotatedLeaf := [⟨⟨11121653979540623,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14311463667729786,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8494412051293995,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14596496416088471,[4, 0, 9, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23533567923275059,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26402 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done .done) .done)
def c26443 : Cut := ⟨26443,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]⟩
def f26443 : AnnotatedLeaf := [⟨⟨18373948844455406,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2725230963433810,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21906213548878779,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨5804852343627616,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23247348337532324,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26443 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c26555 : Cut := ⟨26555,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26555 : AnnotatedLeaf := [⟨⟨20833839874478759,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9682904066621725,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨672931603316589,[9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10201511650169541,[9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30666406843341320,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t26555 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c26558 : Cut := ⟨26558,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26558 : AnnotatedLeaf := [⟨⟨25791993190767319,[4, 0, 6, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23691634302556151,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨3604010786345999,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9737928532727851,[2, 7, 1, 5, 12, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9232027225530614,[2, 1, 5, 12, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t26558 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
def c26599 : Cut := ⟨26599,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-9518938776799475,-5439393586742557),(-4305441243766195,-2240896058555428),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f26599 : AnnotatedLeaf := [⟨⟨23276056420037656,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5414613340440883,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨14503689045213787,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6950330869426245,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21912904362809363,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26599 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def cuts : List Cut := [c26190,c26191,c26261,c26402,c26443,c26555,c26558,c26599]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26190,t26190,c26190.box),(f26191,t26191,c26191.box),(f26261,t26261,c26261.box),(f26402,t26402,c26402.box),(f26443,t26443,c26443.box),(f26555,t26555,c26555.box),(f26558,t26558,c26558.box),(f26599,t26599,c26599.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26190 : FifthStrict.CornerKernel.rawCheck f26190 t26190 c26190.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26190 : StrictCut c26190 := physical c26190 f26190 t26190 check26190
theorem check26191 : FifthStrict.CornerKernel.rawCheck f26191 t26191 c26191.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26191 : StrictCut c26191 := physical c26191 f26191 t26191 check26191
theorem check26261 : FifthStrict.CornerKernel.rawCheck f26261 t26261 c26261.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26261 : StrictCut c26261 := physical c26261 f26261 t26261 check26261
theorem check26402 : FifthStrict.CornerKernel.rawCheck f26402 t26402 c26402.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26402 : StrictCut c26402 := physical c26402 f26402 t26402 check26402
theorem check26443 : FifthStrict.CornerKernel.rawCheck f26443 t26443 c26443.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26443 : StrictCut c26443 := physical c26443 f26443 t26443 check26443
theorem check26555 : FifthStrict.CornerKernel.rawCheck f26555 t26555 c26555.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26555 : StrictCut c26555 := physical c26555 f26555 t26555 check26555
theorem check26558 : FifthStrict.CornerKernel.rawCheck f26558 t26558 c26558.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26558 : StrictCut c26558 := physical c26558 f26558 t26558 check26558
theorem check26599 : FifthStrict.CornerKernel.rawCheck f26599 t26599 c26599.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26599 : StrictCut c26599 := physical c26599 f26599 t26599 check26599
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26190
  · exact area26191
  · exact area26261
  · exact area26402
  · exact area26443
  · exact area26555
  · exact area26558
  · exact area26599
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0392
