import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0268
def c11232 : Cut := ⟨11232,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f11232 : AnnotatedLeaf := [⟨⟨3371367443279006,[0, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨38997814528858357,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29688412065790571,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t11232 : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done .done) .done)
def c11269 : Cut := ⟨11269,[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12360755357810516),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f11269 : AnnotatedLeaf := [⟨⟨26336147523036583,[4, 12, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19387140856015972,[4, 0, 2, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨26334305658875379,[4, 0, 9, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t11269 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c11352 : Cut := ⟨11352,[(62489100142917890,63668139768255964),(313035020527258482,314803579965265592),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f11352 : AnnotatedLeaf := [⟨⟨6976523156340685,[0, 9, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨38132867740059575,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26948203141527674,[0, 9, 6, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t11352 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done .done) .done)
def c11380 : Cut := ⟨11380,[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f11380 : AnnotatedLeaf := [⟨⟨25381393816197463,[0, 9, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22934527396542165,[0, 2, 7, 11, 5]⟩,.terminal⟩,⟨⟨23741672825188307,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t11380 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done .done) .done)
def c11403 : Cut := ⟨11403,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-844915642347366),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f11403 : AnnotatedLeaf := [⟨⟨30508576140758691,[0, 2, 1, 9, 8, 5, 10, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨6311310794843003,[2, 7, 1, 5, 10, 11, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35237707102326241,[0, 6, 2, 7, 1, 9, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t11403 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c11412 : Cut := ⟨11412,[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4340219841528600),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f11412 : AnnotatedLeaf := [⟨⟨37093451717869243,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨29316525777322180,[7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5647616542736511,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t11412 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def c11439 : Cut := ⟨11439,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-15547661701420703,-10878787173485114),(-15069044353181680,-12916323731298583),(-10878787173485114,-5902211586912823),(-15945471501977773,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11439 : AnnotatedLeaf := [⟨⟨18913083403298347,[0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨18182389495121538,[0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨34962121139508050,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t11439 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done .done))
def c11447 : Cut := ⟨11447,[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11447 : AnnotatedLeaf := [⟨⟨2979489640035921,[0, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27064039398880939,[0, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42014064999011074,[2, 7, 10, 1, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t11447 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done .done))
def cuts : List Cut := [c11232,c11269,c11352,c11380,c11403,c11412,c11439,c11447]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11232,t11232,c11232.box),(f11269,t11269,c11269.box),(f11352,t11352,c11352.box),(f11380,t11380,c11380.box),(f11403,t11403,c11403.box),(f11412,t11412,c11412.box),(f11439,t11439,c11439.box),(f11447,t11447,c11447.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11232 : FifthStrict.CornerKernel.rawCheck f11232 t11232 c11232.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11232 : StrictCut c11232 := physical c11232 f11232 t11232 check11232
theorem check11269 : FifthStrict.CornerKernel.rawCheck f11269 t11269 c11269.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11269 : StrictCut c11269 := physical c11269 f11269 t11269 check11269
theorem check11352 : FifthStrict.CornerKernel.rawCheck f11352 t11352 c11352.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11352 : StrictCut c11352 := physical c11352 f11352 t11352 check11352
theorem check11380 : FifthStrict.CornerKernel.rawCheck f11380 t11380 c11380.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11380 : StrictCut c11380 := physical c11380 f11380 t11380 check11380
theorem check11403 : FifthStrict.CornerKernel.rawCheck f11403 t11403 c11403.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11403 : StrictCut c11403 := physical c11403 f11403 t11403 check11403
theorem check11412 : FifthStrict.CornerKernel.rawCheck f11412 t11412 c11412.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11412 : StrictCut c11412 := physical c11412 f11412 t11412 check11412
theorem check11439 : FifthStrict.CornerKernel.rawCheck f11439 t11439 c11439.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11439 : StrictCut c11439 := physical c11439 f11439 t11439 check11439
theorem check11447 : FifthStrict.CornerKernel.rawCheck f11447 t11447 c11447.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11447 : StrictCut c11447 := physical c11447 f11447 t11447 check11447
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11232
  · exact area11269
  · exact area11352
  · exact area11380
  · exact area11403
  · exact area11412
  · exact area11439
  · exact area11447
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0268
