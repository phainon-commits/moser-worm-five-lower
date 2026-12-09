import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0062
def c9140 : Cut := ⟨9140,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(6799241983428195,8159090380113834),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f9140 : AnnotatedLeaf := [⟨⟨19478742270996837,[0, 9, 2, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨52578851766931098,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t9140 : CornerProof.Search := .done
def c9144 : Cut := ⟨9144,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f9144 : AnnotatedLeaf := [⟨⟨14072729941153103,[0, 9, 2, 5, 10, 11, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨57984864096774832,[0, 9, 8, 2, 5, 10, 11, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t9144 : CornerProof.Search := .done
def c9154 : Cut := ⟨9154,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9154 : AnnotatedLeaf := [⟨⟨12740167413457821,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨59317426624470114,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t9154 : CornerProof.Search := .done
def c9155 : Cut := ⟨9155,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f9155 : AnnotatedLeaf := [⟨⟨31331438268220373,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨40726155769707562,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t9155 : CornerProof.Search := .done
def c9156 : Cut := ⟨9156,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9156 : AnnotatedLeaf := [⟨⟨23994222250069149,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨48063371787858786,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9156 : CornerProof.Search := .done
def c9157 : Cut := ⟨9157,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f9157 : AnnotatedLeaf := [⟨⟨21494298452382571,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨50563295585545364,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t9157 : CornerProof.Search := .done
def c9160 : Cut := ⟨9160,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9160 : AnnotatedLeaf := [⟨⟨23994222250069149,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨48063371787858786,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9160 : CornerProof.Search := .done
def c9161 : Cut := ⟨9161,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f9161 : AnnotatedLeaf := [⟨⟨21494298452382571,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨50563295585545364,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t9161 : CornerProof.Search := .done
def c9164 : Cut := ⟨9164,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9164 : AnnotatedLeaf := [⟨⟨23994222250069149,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨48063371787858786,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9164 : CornerProof.Search := .done
def c9182 : Cut := ⟨9182,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-2719696793371279,0),(0,2152720621883097)]⟩
def f9182 : AnnotatedLeaf := [⟨⟨2569129496267672,[4, 7, 0, 9, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨69488464541660263,[4, 7, 0, 2, 5, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t9182 : CornerProof.Search := .done
def c9184 : Cut := ⟨9184,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f9184 : AnnotatedLeaf := [⟨⟨28665361332012568,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨43392232705915367,[4, 7, 0, 9, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t9184 : CornerProof.Search := .done
def c9224 : Cut := ⟨9224,[(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4388538781786673),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9224 : AnnotatedLeaf := [⟨⟨38991474829677306,[0, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33066119208250629,[0, 9, 8, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9224 : CornerProof.Search := .done
def c9280 : Cut := ⟨9280,[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12916323731298583,-11839963420357035),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f9280 : AnnotatedLeaf := [⟨⟨33801419757683588,[0, 9, 7, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨38256174280244347,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t9280 : CornerProof.Search := .done
def c9283 : Cut := ⟨9283,[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-11839963420357035),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f9283 : AnnotatedLeaf := [⟨⟨33801419757683588,[0, 9, 7, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨38256174280244347,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t9283 : CornerProof.Search := .done
def c9293 : Cut := ⟨9293,[(62489100142917890,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f9293 : AnnotatedLeaf := [⟨⟨11660141532707563,[0, 9, 6, 2, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨60397452505220372,[2, 7, 10, 3, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t9293 : CornerProof.Search := .done
def c9295 : Cut := ⟨9295,[(62489100142917890,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f9295 : AnnotatedLeaf := [⟨⟨11660141532707563,[0, 9, 6, 2, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨60397452505220372,[2, 7, 10, 3, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t9295 : CornerProof.Search := .done
def c9297 : Cut := ⟨9297,[(62489100142917890,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f9297 : AnnotatedLeaf := [⟨⟨11660141532707563,[0, 9, 6, 2, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨60397452505220372,[2, 7, 10, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t9297 : CornerProof.Search := .done
def c9315 : Cut := ⟨9315,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f9315 : AnnotatedLeaf := [⟨⟨27843269500231151,[4, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44214324537696784,[4, 0, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t9315 : CornerProof.Search := .done
def cuts : List Cut := [c9140,c9144,c9154,c9155,c9156,c9157,c9160,c9161,c9164,c9182,c9184,c9224,c9280,c9283,c9293,c9295,c9297,c9315]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9140,t9140,c9140.box),(f9144,t9144,c9144.box),(f9154,t9154,c9154.box),(f9155,t9155,c9155.box),(f9156,t9156,c9156.box),(f9157,t9157,c9157.box),(f9160,t9160,c9160.box),(f9161,t9161,c9161.box),(f9164,t9164,c9164.box),(f9182,t9182,c9182.box),(f9184,t9184,c9184.box),(f9224,t9224,c9224.box),(f9280,t9280,c9280.box),(f9283,t9283,c9283.box),(f9293,t9293,c9293.box),(f9295,t9295,c9295.box),(f9297,t9297,c9297.box),(f9315,t9315,c9315.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9140 : FifthStrict.CornerKernel.rawCheck f9140 t9140 c9140.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9140 : StrictCut c9140 := physical c9140 f9140 t9140 check9140
theorem check9144 : FifthStrict.CornerKernel.rawCheck f9144 t9144 c9144.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9144 : StrictCut c9144 := physical c9144 f9144 t9144 check9144
theorem check9154 : FifthStrict.CornerKernel.rawCheck f9154 t9154 c9154.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9154 : StrictCut c9154 := physical c9154 f9154 t9154 check9154
theorem check9155 : FifthStrict.CornerKernel.rawCheck f9155 t9155 c9155.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9155 : StrictCut c9155 := physical c9155 f9155 t9155 check9155
theorem check9156 : FifthStrict.CornerKernel.rawCheck f9156 t9156 c9156.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9156 : StrictCut c9156 := physical c9156 f9156 t9156 check9156
theorem check9157 : FifthStrict.CornerKernel.rawCheck f9157 t9157 c9157.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9157 : StrictCut c9157 := physical c9157 f9157 t9157 check9157
theorem check9160 : FifthStrict.CornerKernel.rawCheck f9160 t9160 c9160.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9160 : StrictCut c9160 := physical c9160 f9160 t9160 check9160
theorem check9161 : FifthStrict.CornerKernel.rawCheck f9161 t9161 c9161.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9161 : StrictCut c9161 := physical c9161 f9161 t9161 check9161
theorem check9164 : FifthStrict.CornerKernel.rawCheck f9164 t9164 c9164.box = true := check_of_batch batchCheckOK 8 rfl
theorem area9164 : StrictCut c9164 := physical c9164 f9164 t9164 check9164
theorem check9182 : FifthStrict.CornerKernel.rawCheck f9182 t9182 c9182.box = true := check_of_batch batchCheckOK 9 rfl
theorem area9182 : StrictCut c9182 := physical c9182 f9182 t9182 check9182
theorem check9184 : FifthStrict.CornerKernel.rawCheck f9184 t9184 c9184.box = true := check_of_batch batchCheckOK 10 rfl
theorem area9184 : StrictCut c9184 := physical c9184 f9184 t9184 check9184
theorem check9224 : FifthStrict.CornerKernel.rawCheck f9224 t9224 c9224.box = true := check_of_batch batchCheckOK 11 rfl
theorem area9224 : StrictCut c9224 := physical c9224 f9224 t9224 check9224
theorem check9280 : FifthStrict.CornerKernel.rawCheck f9280 t9280 c9280.box = true := check_of_batch batchCheckOK 12 rfl
theorem area9280 : StrictCut c9280 := physical c9280 f9280 t9280 check9280
theorem check9283 : FifthStrict.CornerKernel.rawCheck f9283 t9283 c9283.box = true := check_of_batch batchCheckOK 13 rfl
theorem area9283 : StrictCut c9283 := physical c9283 f9283 t9283 check9283
theorem check9293 : FifthStrict.CornerKernel.rawCheck f9293 t9293 c9293.box = true := check_of_batch batchCheckOK 14 rfl
theorem area9293 : StrictCut c9293 := physical c9293 f9293 t9293 check9293
theorem check9295 : FifthStrict.CornerKernel.rawCheck f9295 t9295 c9295.box = true := check_of_batch batchCheckOK 15 rfl
theorem area9295 : StrictCut c9295 := physical c9295 f9295 t9295 check9295
theorem check9297 : FifthStrict.CornerKernel.rawCheck f9297 t9297 c9297.box = true := check_of_batch batchCheckOK 16 rfl
theorem area9297 : StrictCut c9297 := physical c9297 f9297 t9297 check9297
theorem check9315 : FifthStrict.CornerKernel.rawCheck f9315 t9315 c9315.box = true := check_of_batch batchCheckOK 17 rfl
theorem area9315 : StrictCut c9315 := physical c9315 f9315 t9315 check9315
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9140
  · exact area9144
  · exact area9154
  · exact area9155
  · exact area9156
  · exact area9157
  · exact area9160
  · exact area9161
  · exact area9164
  · exact area9182
  · exact area9184
  · exact area9224
  · exact area9280
  · exact area9283
  · exact area9293
  · exact area9295
  · exact area9297
  · exact area9315
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0062
