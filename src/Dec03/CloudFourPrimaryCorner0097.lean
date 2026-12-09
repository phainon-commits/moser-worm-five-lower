import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0097
def c261 : Cut := ⟨261,[(66026219018932111,68384298269608258),(31834069884127981,35371188760142201),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-13306490382856050,-12916323731298583),(-17678029156913310,-16318180760227671),(-15069044353181680,-13782501407918720),(-4914369706791228,-2719696793371279),(-4305441243766195,-3148372824622464)]⟩
def f261 : AnnotatedLeaf := [⟨⟨49054984769425152,[5, 2, 6, 1, 7, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23002609268502784,[7, 0, 4, 5, 2, 6, 1]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩]
def t261 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (0,1) .done .done) .done))
def c1064 : Cut := ⟨1064,[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f1064 : AnnotatedLeaf := [⟨⟨35741144040820480,[7, 1, 4, 5, 0, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨36316449997107456,[7, 1, 8, 5, 0, 2]⟩,.terminal⟩]
def t1064 : CornerProof.Search := (.branch (1,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)
def c1209 : Cut := ⟨1209,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7444009912143859,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f1209 : AnnotatedLeaf := [⟨⟨49815806811831296,[10, 11, 4, 12, 0, 2]⟩,.terminal⟩,⟨⟨22241787226096640,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t1209 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (0,3) .done .done) .done) .done)
def c1251 : Cut := ⟨1251,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-5112711476972357),(6799241983428195,8159090380113834),(-10763603109415486,-8822731093427956),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f1251 : AnnotatedLeaf := [⟨⟨37819706949901824,[4, 0, 2, 7, 1, 3]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34237887088026112,[3, 5, 0, 6, 2, 1]⟩,.terminal⟩]
def t1251 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (1,1) .done .done) .done) .done)
def c2314 : Cut := ⟨2314,[(66615738831601147,67205258644270184),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(14278408165199210,14958332363542030),(-10763603109415486,-9687242798473938),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f2314 : AnnotatedLeaf := [⟨⟨58237312249047808,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨13820281788880128,[0, 2, 7, 1, 5]⟩,.terminal⟩]
def t2314 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)
def c2396 : Cut := ⟨2396,[(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-10878787173485114,-6232708065423422),(-6363732550390408,-4305441243766195),(-15612527947573646,-10878787173485114),(-13229238877439868,-8610882487532389),(-9843642365181379,0),(2152720621883097,3918356495505730)]⟩
def f2396 : AnnotatedLeaf := [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩]
def t2396 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
def c2469 : Cut := ⟨2469,[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,12240474660114586),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]⟩
def f2469 : AnnotatedLeaf := [⟨⟨52477358075853056,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨19580235962074880,[12, 9, 2, 1, 11, 4]⟩,.terminal⟩]
def t2469 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (2,0) .done .done) .done) .done)
def c4149 : Cut := ⟨4149,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-10878787173485114,-10198862975142295),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4149 : AnnotatedLeaf := [⟨⟨36387462980156416,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨35670131057771520,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩]
def t4149 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) .done (.branch (2,0) .done .done)))
def cuts : List Cut := [c261,c1064,c1209,c1251,c2314,c2396,c2469,c4149]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f261,t261,c261.box),(f1064,t1064,c1064.box),(f1209,t1209,c1209.box),(f1251,t1251,c1251.box),(f2314,t2314,c2314.box),(f2396,t2396,c2396.box),(f2469,t2469,c2469.box),(f4149,t4149,c4149.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check261 : FifthStrict.CornerKernel.rawCheck f261 t261 c261.box = true := check_of_batch batchCheckOK 0 rfl
theorem area261 : StrictCut c261 := physical c261 f261 t261 check261
theorem check1064 : FifthStrict.CornerKernel.rawCheck f1064 t1064 c1064.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1064 : StrictCut c1064 := physical c1064 f1064 t1064 check1064
theorem check1209 : FifthStrict.CornerKernel.rawCheck f1209 t1209 c1209.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1209 : StrictCut c1209 := physical c1209 f1209 t1209 check1209
theorem check1251 : FifthStrict.CornerKernel.rawCheck f1251 t1251 c1251.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1251 : StrictCut c1251 := physical c1251 f1251 t1251 check1251
theorem check2314 : FifthStrict.CornerKernel.rawCheck f2314 t2314 c2314.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2314 : StrictCut c2314 := physical c2314 f2314 t2314 check2314
theorem check2396 : FifthStrict.CornerKernel.rawCheck f2396 t2396 c2396.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2396 : StrictCut c2396 := physical c2396 f2396 t2396 check2396
theorem check2469 : FifthStrict.CornerKernel.rawCheck f2469 t2469 c2469.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2469 : StrictCut c2469 := physical c2469 f2469 t2469 check2469
theorem check4149 : FifthStrict.CornerKernel.rawCheck f4149 t4149 c4149.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4149 : StrictCut c4149 := physical c4149 f4149 t4149 check4149
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area261
  · exact area1064
  · exact area1209
  · exact area1251
  · exact area2314
  · exact area2396
  · exact area2469
  · exact area4149
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0097
