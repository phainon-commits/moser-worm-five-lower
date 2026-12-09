import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0026
def c1374 : Cut := ⟨1374,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-15011942312786324,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]⟩
def f1374 : AnnotatedLeaf := [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t1374 : CornerProof.Search := (.branch (0,3) .done .done)
def c2376 : Cut := ⟨2376,[(0,4716158501352293),(382008838609535774,389083076361564214),(0,7074237752028440),(16318180760227669,21757574346970226),(1456665880754924,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,10561076594460605),(0,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f2376 : AnnotatedLeaf := [⟨⟨49130585360139008,[1, 4, 0, 9, 2, 10, 3]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1605847071532800,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨12991356722306816,[1, 4, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨8329804883949312,[0, 2, 3, 11, 4]⟩,.terminal⟩]
def t2376 : CornerProof.Search := (.branch (0,3) .done .done)
def c4145 : Cut := ⟨4145,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f4145 : AnnotatedLeaf := [⟨⟨50745242319172096,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨6218951918656256,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10895340934921728,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨4198058865177856,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩]
def t4145 : CornerProof.Search := (.branch (0,1) .done .done)
def c5364 : Cut := ⟨5364,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6996342021120067),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5364 : AnnotatedLeaf := [⟨⟨23228936921662464,[0, 9, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨40024439625098752,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2420992763525120,[0, 9, 6, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨6383224727641600,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩]
def t5364 : CornerProof.Search := (.branch (2,1) .done .done)
def c5560 : Cut := ⟨5560,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f5560 : AnnotatedLeaf := [⟨⟨23054040301087744,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨2992356137312768,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨32881070522369024,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨13130127077158400,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t5560 : CornerProof.Search := (.branch (0,0) .done .done)
def c5561 : Cut := ⟨5561,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f5561 : AnnotatedLeaf := [⟨⟨23054040301087744,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨2992356137312768,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨32881070522369024,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨13130127077158400,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t5561 : CornerProof.Search := (.branch (0,0) .done .done)
def c5563 : Cut := ⟨5563,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f5563 : AnnotatedLeaf := [⟨⟨23054040301087744,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨2992356137312768,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨32881070522369024,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨13130127077158400,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t5563 : CornerProof.Search := (.branch (0,0) .done .done)
def c5574 : Cut := ⟨5574,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5574 : AnnotatedLeaf := [⟨⟨23054040301087744,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨2992356137312768,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨32881070522369024,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨13130127077158400,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t5574 : CornerProof.Search := (.branch (0,0) .done .done)
def cuts : List Cut := [c1374,c2376,c4145,c5364,c5560,c5561,c5563,c5574]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1374,t1374,c1374.box),(f2376,t2376,c2376.box),(f4145,t4145,c4145.box),(f5364,t5364,c5364.box),(f5560,t5560,c5560.box),(f5561,t5561,c5561.box),(f5563,t5563,c5563.box),(f5574,t5574,c5574.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1374 : FifthStrict.CornerKernel.rawCheck f1374 t1374 c1374.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1374 : StrictCut c1374 := physical c1374 f1374 t1374 check1374
theorem check2376 : FifthStrict.CornerKernel.rawCheck f2376 t2376 c2376.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2376 : StrictCut c2376 := physical c2376 f2376 t2376 check2376
theorem check4145 : FifthStrict.CornerKernel.rawCheck f4145 t4145 c4145.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4145 : StrictCut c4145 := physical c4145 f4145 t4145 check4145
theorem check5364 : FifthStrict.CornerKernel.rawCheck f5364 t5364 c5364.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5364 : StrictCut c5364 := physical c5364 f5364 t5364 check5364
theorem check5560 : FifthStrict.CornerKernel.rawCheck f5560 t5560 c5560.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5560 : StrictCut c5560 := physical c5560 f5560 t5560 check5560
theorem check5561 : FifthStrict.CornerKernel.rawCheck f5561 t5561 c5561.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5561 : StrictCut c5561 := physical c5561 f5561 t5561 check5561
theorem check5563 : FifthStrict.CornerKernel.rawCheck f5563 t5563 c5563.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5563 : StrictCut c5563 := physical c5563 f5563 t5563 check5563
theorem check5574 : FifthStrict.CornerKernel.rawCheck f5574 t5574 c5574.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5574 : StrictCut c5574 := physical c5574 f5574 t5574 check5574
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1374
  · exact area2376
  · exact area4145
  · exact area5364
  · exact area5560
  · exact area5561
  · exact area5563
  · exact area5574
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0026
