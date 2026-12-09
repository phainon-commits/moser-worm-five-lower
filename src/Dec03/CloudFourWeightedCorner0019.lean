import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0019
def c20220 : Cut := ⟨20220,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20220 : AnnotatedLeaf := [⟨⟨22299450120266423,[4, 7, 0, 9, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨49758143917661512,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t20220 : CornerProof.Search := (.branch (0,1) .done .done)
def c20301 : Cut := ⟨20301,[(0,4716158501352293),(141484755040568805,155633230544625685),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,11294675503810359),(10878787173485113,16318180760227669),(8718821160521502,17221764975064777),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]⟩
def f20301 : AnnotatedLeaf := [⟨⟨34979864206213858,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37077729831714077,[0, 8, 10, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t20301 : CornerProof.Search := (.branch (1,1) .done .done)
def c20364 : Cut := ⟨20364,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]⟩
def f20364 : AnnotatedLeaf := [⟨⟨55607703597071573,[2, 7, 10, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16449890440856362,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20364 : CornerProof.Search := (.branch (1,3) .done .done)
def c20527 : Cut := ⟨20527,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f20527 : AnnotatedLeaf := [⟨⟨32739847970881632,[0, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨39317746067046303,[0, 9, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t20527 : CornerProof.Search := (.branch (1,0) .done .done)
def c20748 : Cut := ⟨20748,[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(-3628445736261054,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f20748 : AnnotatedLeaf := [⟨⟨48450660963513536,[4, 9, 6, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23606933074414399,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20748 : CornerProof.Search := (.branch (2,3) .done .done)
def c21146 : Cut := ⟨21146,[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f21146 : AnnotatedLeaf := [⟨⟨31124604366466687,[0, 8, 5, 10, 11, 1, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨40932989671461248,[0, 2, 10, 11, 7]⟩,.terminal⟩]
def t21146 : CornerProof.Search := (.branch (2,0) .done .done)
def c21196 : Cut := ⟨21196,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8341792409797000),(-12238635570170754,-10878787173485114),(9418152720738549,9687242798473936),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]⟩
def f21196 : AnnotatedLeaf := [⟨⟨41611755561994306,[4, 7, 0, 9, 2, 8, 10, 1, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨30445838475933629,[4, 7, 0, 9, 2, 8, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t21196 : CornerProof.Search := (.branch (1,3) .done .done)
def c21238 : Cut := ⟨21238,[(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-2719696793371279,0),(9687242798473936,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f21238 : AnnotatedLeaf := [⟨⟨41414447818287622,[0, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30643146219640313,[0, 9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t21238 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c20220,c20301,c20364,c20527,c20748,c21146,c21196,c21238]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20220,t20220,c20220.box),(f20301,t20301,c20301.box),(f20364,t20364,c20364.box),(f20527,t20527,c20527.box),(f20748,t20748,c20748.box),(f21146,t21146,c21146.box),(f21196,t21196,c21196.box),(f21238,t21238,c21238.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20220 : FifthStrict.CornerKernel.rawCheck f20220 t20220 c20220.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20220 : StrictCut c20220 := physical c20220 f20220 t20220 check20220
theorem check20301 : FifthStrict.CornerKernel.rawCheck f20301 t20301 c20301.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20301 : StrictCut c20301 := physical c20301 f20301 t20301 check20301
theorem check20364 : FifthStrict.CornerKernel.rawCheck f20364 t20364 c20364.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20364 : StrictCut c20364 := physical c20364 f20364 t20364 check20364
theorem check20527 : FifthStrict.CornerKernel.rawCheck f20527 t20527 c20527.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20527 : StrictCut c20527 := physical c20527 f20527 t20527 check20527
theorem check20748 : FifthStrict.CornerKernel.rawCheck f20748 t20748 c20748.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20748 : StrictCut c20748 := physical c20748 f20748 t20748 check20748
theorem check21146 : FifthStrict.CornerKernel.rawCheck f21146 t21146 c21146.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21146 : StrictCut c21146 := physical c21146 f21146 t21146 check21146
theorem check21196 : FifthStrict.CornerKernel.rawCheck f21196 t21196 c21196.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21196 : StrictCut c21196 := physical c21196 f21196 t21196 check21196
theorem check21238 : FifthStrict.CornerKernel.rawCheck f21238 t21238 c21238.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21238 : StrictCut c21238 := physical c21238 f21238 t21238 check21238
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20220
  · exact area20301
  · exact area20364
  · exact area20527
  · exact area20748
  · exact area21146
  · exact area21196
  · exact area21238
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0019
