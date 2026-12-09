import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0716
def c27467 : Cut := ⟨27467,[(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]⟩
def f27467 : AnnotatedLeaf := [⟨⟨4146000346333193,[0, 6, 2, 7, 9, 3, 4, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34928528393537133,[0, 11, 6, 2, 7, 9, 3, 4, 10]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨14645676891586538,[0, 2, 7, 1, 3, 5, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18337388406471070,[0, 2, 7, 9, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t27467 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) (.branch (2,3) .done .done) .done)))
def c27470 : Cut := ⟨27470,[(70742377520284405,75458536021636699),(339563412097365133,360786125353450453),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-4305441243766195),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]⟩
def f27470 : AnnotatedLeaf := [⟨⟨19825960939183036,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16124138234337220,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨1378562438404432,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨34728932426003246,[0, 2, 7, 10, 11, 3, 8, 5]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 2 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t27470 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (2,0) (.branch (1,3) .done .done) .done) .done) .done)
def c27571 : Cut := ⟨27571,[(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f27571 : AnnotatedLeaf := [⟨⟨22899203922188171,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2959218325623577,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨37958582109417633,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨8240589680698552,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t27571 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (2,3) .done .done))))
def c27739 : Cut := ⟨27739,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,14148475504056880),(-16998104958570491,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f27739 : AnnotatedLeaf := [⟨⟨1375140639436353,[0, 2, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨38695521176481421,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨7124569878804845,[9, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24862362343205315,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t27739 : CornerProof.Search := (.branch (1,0) (.branch (2,3) (.branch (0,3) (.branch (1,1) .done .done) .done) .done) .done)
def c27846 : Cut := ⟨27846,[(56593902016227524,61310060517579817),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f27846 : AnnotatedLeaf := [⟨⟨13965343013161537,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6989095477118047,[0, 9, 2, 1, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36154228537596917,[2, 10, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14948927010051433,[0, 7, 8, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t27846 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) (.branch (2,1) (.branch (2,3) .done .done) .done) .done))
def c27879 : Cut := ⟨27879,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f27879 : AnnotatedLeaf := [⟨⟨10659370513262300,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33411592242575257,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15088864890374587,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12897766391715791,[0, 9, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27879 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done))
def c27971 : Cut := ⟨27971,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-2690900777353873,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]⟩
def f27971 : AnnotatedLeaf := [⟨⟨5263699235400872,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨13952333316740699,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨14704030212160716,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38137531273625647,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t27971 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (1,3) (.branch (0,0) .done .done) .done)) .done)
def c28032 : Cut := ⟨28032,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(-7479166181771017,-6799241983428197),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f28032 : AnnotatedLeaf := [⟨⟨28460870138295373,[4, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15866995505999108,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7665353755713232,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20064374637920222,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28032 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done)
def cuts : List Cut := [c27467,c27470,c27571,c27739,c27846,c27879,c27971,c28032]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27467,t27467,c27467.box),(f27470,t27470,c27470.box),(f27571,t27571,c27571.box),(f27739,t27739,c27739.box),(f27846,t27846,c27846.box),(f27879,t27879,c27879.box),(f27971,t27971,c27971.box),(f28032,t28032,c28032.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27467 : FifthStrict.CornerKernel.rawCheck f27467 t27467 c27467.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27467 : StrictCut c27467 := physical c27467 f27467 t27467 check27467
theorem check27470 : FifthStrict.CornerKernel.rawCheck f27470 t27470 c27470.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27470 : StrictCut c27470 := physical c27470 f27470 t27470 check27470
theorem check27571 : FifthStrict.CornerKernel.rawCheck f27571 t27571 c27571.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27571 : StrictCut c27571 := physical c27571 f27571 t27571 check27571
theorem check27739 : FifthStrict.CornerKernel.rawCheck f27739 t27739 c27739.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27739 : StrictCut c27739 := physical c27739 f27739 t27739 check27739
theorem check27846 : FifthStrict.CornerKernel.rawCheck f27846 t27846 c27846.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27846 : StrictCut c27846 := physical c27846 f27846 t27846 check27846
theorem check27879 : FifthStrict.CornerKernel.rawCheck f27879 t27879 c27879.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27879 : StrictCut c27879 := physical c27879 f27879 t27879 check27879
theorem check27971 : FifthStrict.CornerKernel.rawCheck f27971 t27971 c27971.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27971 : StrictCut c27971 := physical c27971 f27971 t27971 check27971
theorem check28032 : FifthStrict.CornerKernel.rawCheck f28032 t28032 c28032.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28032 : StrictCut c28032 := physical c28032 f28032 t28032 check28032
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27467
  · exact area27470
  · exact area27571
  · exact area27739
  · exact area27846
  · exact area27879
  · exact area27971
  · exact area28032
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0716
