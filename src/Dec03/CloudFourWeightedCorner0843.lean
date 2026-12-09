import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0843
def c20912 : Cut := ⟨20912,[(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,4079545190056917),(-3229080932824647,-1076360310941549)]⟩
def f20912 : AnnotatedLeaf := [⟨⟨9091423197071471,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16085816852906345,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25687890529588807,[0, 9, 6, 2, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21192463458361311,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20912 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (1,3) (.branch (0,0) (.branch (0,1) .done .done) .done) .done)) .done)
def c20939 : Cut := ⟨20939,[(68384298269608258,69563337894946331),(341331971535372243,343100530973379353),(0,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f20939 : AnnotatedLeaf := [⟨⟨11049660300588607,[6, 2, 10, 1, 8, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨10390858903232479,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7840631771205618,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨42776443062901230,[0, 9, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t20939 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)) .done)
def c21115 : Cut := ⟨21115,[(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-13598483966856393),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f21115 : AnnotatedLeaf := [⟨⟨15774372546374563,[11, 0, 2, 1, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10935452544860599,[5, 6, 1, 4, 11]⟩,.terminal⟩,⟨⟨7421016189771167,[5, 6, 12, 1, 7, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37926752756921606,[11, 2, 1, 4]⟩,.terminal⟩]
def t21115 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (0,3) .done (.branch (2,1) .done (.branch (2,3) .done .done))) .done))
def c21148 : Cut := ⟨21148,[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]⟩
def f21148 : AnnotatedLeaf := [⟨⟨14840186552213458,[0, 8, 5, 10, 11, 4]⟩,.terminal⟩,⟨⟨9306724658758148,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨20723565742809282,[0, 8, 5, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨27187117084147046,[0, 2, 10, 3, 7]⟩,.terminal⟩]
def t21148 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done))
def c21312 : Cut := ⟨21312,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f21312 : AnnotatedLeaf := [⟨⟨21873832861824553,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨16591667936466439,[0, 9, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10294868171968388,[0, 9, 8, 2, 3, 1, 4, 7]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩,⟨⟨23297225067668554,[0, 9, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t21312 : CornerProof.Search := (.branch (2,3) (.branch (0,0) (.branch (0,3) .done (.branch (1,0) .done (.branch (0,1) .done .done))) .done) .done)
def c21546 : Cut := ⟨21546,[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f21546 : AnnotatedLeaf := [⟨⟨18799689879469884,[4, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1412296417226070,[9, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨34990550995928029,[5, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16855056745303951,[2, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t21546 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,0) (.branch (1,3) .done .done) .done))) .done)
def c21558 : Cut := ⟨21558,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-10878787173485114,-8159090380113836),(-3927403326437192,0),(-2719696793371279,0),(0,4305441243766194)]⟩
def f21558 : AnnotatedLeaf := [⟨⟨35434607648569016,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15349793061402027,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2994936122066674,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18278257205890217,[0, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t21558 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (2,1) (.branch (0,0) .done (.branch (2,3) .done .done)) .done)) .done)
def c21561 : Cut := ⟨21561,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,4305441243766194)]⟩
def f21561 : AnnotatedLeaf := [⟨⟨13168285430700778,[4, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4497682834208853,[4, 0, 2, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36408586872576814,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17983038900441489,[0, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21561 : CornerProof.Search := (.branch (1,3) (.branch (2,0) (.branch (2,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done)) .done) .done)
def cuts : List Cut := [c20912,c20939,c21115,c21148,c21312,c21546,c21558,c21561]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20912,t20912,c20912.box),(f20939,t20939,c20939.box),(f21115,t21115,c21115.box),(f21148,t21148,c21148.box),(f21312,t21312,c21312.box),(f21546,t21546,c21546.box),(f21558,t21558,c21558.box),(f21561,t21561,c21561.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20912 : FifthStrict.CornerKernel.rawCheck f20912 t20912 c20912.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20912 : StrictCut c20912 := physical c20912 f20912 t20912 check20912
theorem check20939 : FifthStrict.CornerKernel.rawCheck f20939 t20939 c20939.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20939 : StrictCut c20939 := physical c20939 f20939 t20939 check20939
theorem check21115 : FifthStrict.CornerKernel.rawCheck f21115 t21115 c21115.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21115 : StrictCut c21115 := physical c21115 f21115 t21115 check21115
theorem check21148 : FifthStrict.CornerKernel.rawCheck f21148 t21148 c21148.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21148 : StrictCut c21148 := physical c21148 f21148 t21148 check21148
theorem check21312 : FifthStrict.CornerKernel.rawCheck f21312 t21312 c21312.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21312 : StrictCut c21312 := physical c21312 f21312 t21312 check21312
theorem check21546 : FifthStrict.CornerKernel.rawCheck f21546 t21546 c21546.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21546 : StrictCut c21546 := physical c21546 f21546 t21546 check21546
theorem check21558 : FifthStrict.CornerKernel.rawCheck f21558 t21558 c21558.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21558 : StrictCut c21558 := physical c21558 f21558 t21558 check21558
theorem check21561 : FifthStrict.CornerKernel.rawCheck f21561 t21561 c21561.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21561 : StrictCut c21561 := physical c21561 f21561 t21561 check21561
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20912
  · exact area20939
  · exact area21115
  · exact area21148
  · exact area21312
  · exact area21546
  · exact area21558
  · exact area21561
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0843
