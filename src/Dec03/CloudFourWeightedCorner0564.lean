import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0564
def c4778 : Cut := ⟨4778,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4778 : AnnotatedLeaf := [⟨⟨2189485559282752,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨1873288622078604,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14853031899214630,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48043797846841541,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5097990110510406,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4778 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)
def c4838 : Cut := ⟨4838,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4838 : AnnotatedLeaf := [⟨⟨2475298403154491,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16814813011379333,[0, 2, 10, 3, 1, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11914673670604280,[0, 9, 2, 10, 3, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨20605014931773420,[0, 9, 7, 8, 10, 1, 3, 11, 6, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20247794021016410,[0, 9, 8, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t4838 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))
def c5334 : Cut := ⟨5334,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5334 : AnnotatedLeaf := [⟨⟨17873800524628713,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨32520669306232556,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13866064149766307,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨581407506134127,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7215652551166230,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t5334 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))
def c5598 : Cut := ⟨5598,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-8698690430475126),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5598 : AnnotatedLeaf := [⟨⟨23856205128205329,[2, 7, 10, 1, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9136794252020658,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19019251511212020,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7300376854129333,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12744966292360593,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5598 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (0,3) .done .done)))
def c5797 : Cut := ⟨5797,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f5797 : AnnotatedLeaf := [⟨⟨2333058156008560,[0, 6, 2, 7, 10, 11, 1, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨1764719446906377,[0, 2, 7, 11, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3327091946179870,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8113408900026147,[0, 6, 2, 7, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨56519315588806979,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t5797 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) (.branch (2,0) .done .done))
def c5994 : Cut := ⟨5994,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f5994 : AnnotatedLeaf := [⟨⟨2041694715376716,[0, 9, 7, 1, 11, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨472979850784851,[0, 9, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨62781651437318124,[0, 9, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5375133206215417,[0, 9, 6, 7, 10, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨1386134828232825,[0, 9, 6, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5994 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (2,0) .done .done)))
def c6158 : Cut := ⟨6158,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6158 : AnnotatedLeaf := [⟨⟨13344569146367798,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7790409789889003,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9094284604130717,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29903239460566072,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11925091036974343,[0, 9, 6, 2, 1, 8, 4]⟩,(.rotate 4 .terminal)⟩]
def t6158 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) (.branch (1,3) .done .done) .done))
def c6276 : Cut := ⟨6276,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6276 : AnnotatedLeaf := [⟨⟨10556658022794198,[2, 1, 6, 12, 9]⟩,.terminal⟩,⟨⟨5134681116818579,[2, 10, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15515743790141602,[0, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22292332415242545,[8, 5, 10, 1, 4, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18558178692931009,[2, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t6276 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done))
def cuts : List Cut := [c4778,c4838,c5334,c5598,c5797,c5994,c6158,c6276]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4778,t4778,c4778.box),(f4838,t4838,c4838.box),(f5334,t5334,c5334.box),(f5598,t5598,c5598.box),(f5797,t5797,c5797.box),(f5994,t5994,c5994.box),(f6158,t6158,c6158.box),(f6276,t6276,c6276.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4778 : FifthStrict.CornerKernel.rawCheck f4778 t4778 c4778.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4778 : StrictCut c4778 := physical c4778 f4778 t4778 check4778
theorem check4838 : FifthStrict.CornerKernel.rawCheck f4838 t4838 c4838.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4838 : StrictCut c4838 := physical c4838 f4838 t4838 check4838
theorem check5334 : FifthStrict.CornerKernel.rawCheck f5334 t5334 c5334.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5334 : StrictCut c5334 := physical c5334 f5334 t5334 check5334
theorem check5598 : FifthStrict.CornerKernel.rawCheck f5598 t5598 c5598.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5598 : StrictCut c5598 := physical c5598 f5598 t5598 check5598
theorem check5797 : FifthStrict.CornerKernel.rawCheck f5797 t5797 c5797.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5797 : StrictCut c5797 := physical c5797 f5797 t5797 check5797
theorem check5994 : FifthStrict.CornerKernel.rawCheck f5994 t5994 c5994.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5994 : StrictCut c5994 := physical c5994 f5994 t5994 check5994
theorem check6158 : FifthStrict.CornerKernel.rawCheck f6158 t6158 c6158.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6158 : StrictCut c6158 := physical c6158 f6158 t6158 check6158
theorem check6276 : FifthStrict.CornerKernel.rawCheck f6276 t6276 c6276.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6276 : StrictCut c6276 := physical c6276 f6276 t6276 check6276
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4778
  · exact area4838
  · exact area5334
  · exact area5598
  · exact area5797
  · exact area5994
  · exact area6158
  · exact area6276
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0564
