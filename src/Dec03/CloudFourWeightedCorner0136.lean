import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0136
def c32379 : Cut := ⟨32379,[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,14148475504056880),(-16318180760227671,-14958332363542032),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,3392279854105507),(-5439393586742557,0),(0,4305441243766194)]⟩
def f32379 : AnnotatedLeaf := [⟨⟨23856813534327997,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨378387036372116,[0, 2, 3, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨13046764045350702,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨34775629421877119,[2, 5, 10, 1, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t32379 : CornerProof.Search := (.branch (1,3) .done .done)
def c32392 : Cut := ⟨32392,[(66026219018932111,75458536021636699),(160938908858647015,162707468296654125),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f32392 : AnnotatedLeaf := [⟨⟨21239290878480392,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12226194069955366,[0, 9, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨1788624551963740,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨36803484537528435,[0, 8, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t32392 : CornerProof.Search := (.branch (2,3) .done .done)
def c32407 : Cut := ⟨32407,[(0,4716158501352293),(127336279536511924,134410517288540364),(0,14148475504056880),(-2719696793371279,0),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f32407 : AnnotatedLeaf := [⟨⟨20415738511325421,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13656032259931624,[0, 9, 8, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨37616835134634705,[0, 9, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨368988132036185,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t32407 : CornerProof.Search := (.branch (1,3) .done .done)
def c32422 : Cut := ⟨32422,[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]⟩
def f32422 : AnnotatedLeaf := [⟨⟨24667797904161249,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨59914015945092,[4, 0, 2, 3, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨16293835453563609,[0, 9, 8, 3, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31036046664257984,[4, 0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t32422 : CornerProof.Search := (.branch (1,0) .done .done)
def c32447 : Cut := ⟨32447,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f32447 : AnnotatedLeaf := [⟨⟨6452065367300183,[9, 2, 1, 11, 6, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨24089775399654423,[9, 8, 5, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18782567788929942,[9, 2, 3, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22733185482043386,[9, 2, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32447 : CornerProof.Search := (.branch (1,3) .done .done)
def c32676 : Cut := ⟨32676,[(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(3537118876014220,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]⟩
def f32676 : AnnotatedLeaf := [⟨⟨335816922688166,[0, 9, 8, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨34816999453237145,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16415649664560205,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20489127997442418,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t32676 : CornerProof.Search := (.branch (1,1) .done .done)
def c32737 : Cut := ⟨32737,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-6187057417872574,-2465249539320338),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f32737 : AnnotatedLeaf := [⟨⟨11961344941917081,[0, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18060812246953694,[0, 2, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨19274462090375855,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22760974758681304,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32737 : CornerProof.Search := (.branch (0,0) .done .done)
def c32741 : Cut := ⟨32741,[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f32741 : AnnotatedLeaf := [⟨⟨3878067869700025,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15849891643114885,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38767154927751218,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13562479597361806,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t32741 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c32379,c32392,c32407,c32422,c32447,c32676,c32737,c32741]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32379,t32379,c32379.box),(f32392,t32392,c32392.box),(f32407,t32407,c32407.box),(f32422,t32422,c32422.box),(f32447,t32447,c32447.box),(f32676,t32676,c32676.box),(f32737,t32737,c32737.box),(f32741,t32741,c32741.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32379 : FifthStrict.CornerKernel.rawCheck f32379 t32379 c32379.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32379 : StrictCut c32379 := physical c32379 f32379 t32379 check32379
theorem check32392 : FifthStrict.CornerKernel.rawCheck f32392 t32392 c32392.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32392 : StrictCut c32392 := physical c32392 f32392 t32392 check32392
theorem check32407 : FifthStrict.CornerKernel.rawCheck f32407 t32407 c32407.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32407 : StrictCut c32407 := physical c32407 f32407 t32407 check32407
theorem check32422 : FifthStrict.CornerKernel.rawCheck f32422 t32422 c32422.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32422 : StrictCut c32422 := physical c32422 f32422 t32422 check32422
theorem check32447 : FifthStrict.CornerKernel.rawCheck f32447 t32447 c32447.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32447 : StrictCut c32447 := physical c32447 f32447 t32447 check32447
theorem check32676 : FifthStrict.CornerKernel.rawCheck f32676 t32676 c32676.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32676 : StrictCut c32676 := physical c32676 f32676 t32676 check32676
theorem check32737 : FifthStrict.CornerKernel.rawCheck f32737 t32737 c32737.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32737 : StrictCut c32737 := physical c32737 f32737 t32737 check32737
theorem check32741 : FifthStrict.CornerKernel.rawCheck f32741 t32741 c32741.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32741 : StrictCut c32741 := physical c32741 f32741 t32741 check32741
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32379
  · exact area32392
  · exact area32407
  · exact area32422
  · exact area32447
  · exact area32676
  · exact area32737
  · exact area32741
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0136
