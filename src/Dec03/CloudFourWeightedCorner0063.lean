import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0063
def c26854 : Cut := ⟨26854,[(61310060517579817,63668139768255964),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10522455885784097,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-9138777142030188),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f26854 : AnnotatedLeaf := [⟨⟨19745653975606864,[0, 2, 3, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29684215359456208,[0, 6, 2, 3, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨22627724702864863,[2, 7, 3, 11, 4, 0, 6]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩]
def t26854 : CornerProof.Search := (.branch (0,0) .done .done)
def c26859 : Cut := ⟨26859,[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f26859 : AnnotatedLeaf := [⟨⟨19745653975606864,[0, 2, 3, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29684215359456208,[0, 6, 2, 3, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22627724702864863,[2, 7, 3, 11, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t26859 : CornerProof.Search := (.branch (0,1) .done .done)
def c26880 : Cut := ⟨26880,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f26880 : AnnotatedLeaf := [⟨⟨24709613358327023,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41738607912266496,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5609372767334416,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t26880 : CornerProof.Search := (.branch (0,3) .done .done)
def c26919 : Cut := ⟨26919,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def f26919 : AnnotatedLeaf := [⟨⟨31149052499317439,[0, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12822186177237958,[0, 9, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28086355361372537,[2, 7, 10, 1, 8, 5, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t26919 : CornerProof.Search := (.branch (0,3) .done .done)
def c26985 : Cut := ⟨26985,[(66026219018932111,75458536021636699),(339563412097365133,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-5439393586742557),(-17221764975064777,-764718422486914),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]⟩
def f26985 : AnnotatedLeaf := [⟨⟨15132634675516992,[9, 2, 1, 12]⟩,.terminal⟩,⟨⟨34174798863327663,[9, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22750160499083280,[9, 2, 1, 4, 12]⟩,.terminal⟩]
def t26985 : CornerProof.Search := (.branch (2,0) .done .done)
def c27010 : Cut := ⟨27010,[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f27010 : AnnotatedLeaf := [⟨⟨21215541992522184,[4, 0, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13878930681700126,[4, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36963121363705625,[4, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t27010 : CornerProof.Search := (.branch (0,0) .done .done)
def c27209 : Cut := ⟨27209,[(69563337894946331,70742377520284405),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f27209 : AnnotatedLeaf := [⟨⟨44358733648698720,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6137903041869225,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21560957347359989,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t27209 : CornerProof.Search := (.branch (2,1) .done .done)
def c27266 : Cut := ⟨27266,[(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(1768559438007110,7074237752028440),(-1359848396685640,0),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f27266 : AnnotatedLeaf := [⟨⟨4680605360129776,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42938022201525713,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24438966476272446,[6, 2, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩]
def t27266 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c26854,c26859,c26880,c26919,c26985,c27010,c27209,c27266]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26854,t26854,c26854.box),(f26859,t26859,c26859.box),(f26880,t26880,c26880.box),(f26919,t26919,c26919.box),(f26985,t26985,c26985.box),(f27010,t27010,c27010.box),(f27209,t27209,c27209.box),(f27266,t27266,c27266.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26854 : FifthStrict.CornerKernel.rawCheck f26854 t26854 c26854.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26854 : StrictCut c26854 := physical c26854 f26854 t26854 check26854
theorem check26859 : FifthStrict.CornerKernel.rawCheck f26859 t26859 c26859.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26859 : StrictCut c26859 := physical c26859 f26859 t26859 check26859
theorem check26880 : FifthStrict.CornerKernel.rawCheck f26880 t26880 c26880.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26880 : StrictCut c26880 := physical c26880 f26880 t26880 check26880
theorem check26919 : FifthStrict.CornerKernel.rawCheck f26919 t26919 c26919.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26919 : StrictCut c26919 := physical c26919 f26919 t26919 check26919
theorem check26985 : FifthStrict.CornerKernel.rawCheck f26985 t26985 c26985.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26985 : StrictCut c26985 := physical c26985 f26985 t26985 check26985
theorem check27010 : FifthStrict.CornerKernel.rawCheck f27010 t27010 c27010.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27010 : StrictCut c27010 := physical c27010 f27010 t27010 check27010
theorem check27209 : FifthStrict.CornerKernel.rawCheck f27209 t27209 c27209.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27209 : StrictCut c27209 := physical c27209 f27209 t27209 check27209
theorem check27266 : FifthStrict.CornerKernel.rawCheck f27266 t27266 c27266.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27266 : StrictCut c27266 := physical c27266 f27266 t27266 check27266
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26854
  · exact area26859
  · exact area26880
  · exact area26919
  · exact area26985
  · exact area27010
  · exact area27209
  · exact area27266
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0063
