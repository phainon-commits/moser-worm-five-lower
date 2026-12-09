import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0228
def c1507 : Cut := ⟨1507,[(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(7074237752028440,8842797190035550),(-13598483966856393,-12918559768513574),(-9418152720738551,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9712291459313401),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f1507 : AnnotatedLeaf := [⟨⟨63369725975241984,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5549373012652800,[11, 5, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2996317041497088,[8, 5, 4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨142178008536064,[2, 1, 5, 4, 0, 9, 6]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t1507 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done (.branch (1,0) (.branch (1,1) .done .done) .done)) .done))))
def c4996 : Cut := ⟨4996,[(70152857707615368,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4996 : AnnotatedLeaf := [⟨⟨5272693385854208,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨14571580601945344,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨46626312049701632,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨5587008000426752,[6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩]
def t4996 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (2,0) (.branch (1,3) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) .done .done)))) .done)))
def c5824 : Cut := ⟨5824,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f5824 : AnnotatedLeaf := [⟨⟨5915639920224768,[6, 2, 10, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨38594879299576832,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨14315330847833856,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨13231743970292480,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩]
def t5824 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (0,0) .done (.branch (1,3) (.branch (2,0) (.branch (1,0) .done .done) .done) .done))) .done))
def c6546 : Cut := ⟨6546,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f6546 : AnnotatedLeaf := [⟨⟨30593080661982976,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨20693654111588608,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨14482240942016256,[7, 0, 2, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨6288618322340096,[7, 0, 2, 8, 10, 1, 11, 4]⟩,.terminal⟩]
def t6546 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (2,1) .done (.branch (0,3) (.branch (0,0) .done .done) .done))))) .done)
def c11636 : Cut := ⟨11636,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f11636 : AnnotatedLeaf := [⟨⟨1990895706633216,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨38911264148785920,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨8221221470376448,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨22934212712132352,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩]
def t11636 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (1,1) (.branch (0,0) .done .done) .done)) .done))))
def c19091 : Cut := ⟨19091,[(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-1359848396685640,-679924198342820),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(94134599699268,2152720621883097)]⟩
def f19091 : AnnotatedLeaf := [⟨⟨19004812049934336,[6, 4, 7, 0, 2, 8, 3, 1]⟩,.terminal⟩,⟨⟨44776617988761600,[6, 4, 7, 0, 2, 8, 5, 1]⟩,.terminal⟩,⟨⟨7532752124238848,[6, 4, 7, 0, 9, 3, 1]⟩,.terminal⟩,⟨⟨743411874993152,[0, 9, 3, 1, 11, 6, 4]⟩,.terminal⟩]
def t19091 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) .done (.branch (1,1) (.branch (2,3) (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done) .done)))
def c20978 : Cut := ⟨20978,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4152164653184357,0),(10878787173485113,16318180760227669),(-4305441243766195,-409395220526487),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f20978 : AnnotatedLeaf := [⟨⟨34882870711625728,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨20909736274582528,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨3922045526766848,[1, 11, 5, 0, 9, 2]⟩,.terminal⟩,⟨⟨12342941524952832,[5, 0, 9, 2, 1, 3]⟩,.terminal⟩]
def t20978 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (0,3) .done (.branch (2,1) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (2,0) .done .done))))) .done) .done)
def c915 : Cut := ⟨915,[(61310060517579817,61604820423914335),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-4249526239642623,-4079545190056918),(-2152720621883098,-2018175583015405),(-8159090380113836,-7479166181771017),(-3229080932824647,-2313251971032673),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f915 : AnnotatedLeaf := [⟨⟨19366682449925120,[9, 2, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18475082206849536,[3, 4, 12, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨14838620529956864,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12419143195105536,[2, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨6958065656090880,[0, 6, 2, 1, 11, 3, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t915 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (0,3) (.branch (0,0) (.branch (2,3) (.branch (1,3) .done (.branch (1,1) .done .done)) .done) .done) .done)) .done)
def cuts : List Cut := [c1507,c4996,c5824,c6546,c11636,c19091,c20978,c915]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1507,t1507,c1507.box),(f4996,t4996,c4996.box),(f5824,t5824,c5824.box),(f6546,t6546,c6546.box),(f11636,t11636,c11636.box),(f19091,t19091,c19091.box),(f20978,t20978,c20978.box),(f915,t915,c915.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1507 : FifthStrict.CornerKernel.rawCheck f1507 t1507 c1507.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1507 : StrictCut c1507 := physical c1507 f1507 t1507 check1507
theorem check4996 : FifthStrict.CornerKernel.rawCheck f4996 t4996 c4996.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4996 : StrictCut c4996 := physical c4996 f4996 t4996 check4996
theorem check5824 : FifthStrict.CornerKernel.rawCheck f5824 t5824 c5824.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5824 : StrictCut c5824 := physical c5824 f5824 t5824 check5824
theorem check6546 : FifthStrict.CornerKernel.rawCheck f6546 t6546 c6546.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6546 : StrictCut c6546 := physical c6546 f6546 t6546 check6546
theorem check11636 : FifthStrict.CornerKernel.rawCheck f11636 t11636 c11636.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11636 : StrictCut c11636 := physical c11636 f11636 t11636 check11636
theorem check19091 : FifthStrict.CornerKernel.rawCheck f19091 t19091 c19091.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19091 : StrictCut c19091 := physical c19091 f19091 t19091 check19091
theorem check20978 : FifthStrict.CornerKernel.rawCheck f20978 t20978 c20978.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20978 : StrictCut c20978 := physical c20978 f20978 t20978 check20978
theorem check915 : FifthStrict.CornerKernel.rawCheck f915 t915 c915.box = true := check_of_batch batchCheckOK 7 rfl
theorem area915 : StrictCut c915 := physical c915 f915 t915 check915
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1507
  · exact area4996
  · exact area5824
  · exact area6546
  · exact area11636
  · exact area19091
  · exact area20978
  · exact area915
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0228
