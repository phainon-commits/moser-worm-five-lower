import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0234
def c12843 : Cut := ⟨12843,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f12843 : AnnotatedLeaf := [⟨⟨13117368542547456,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨33592944436477696,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14450494369980160,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨10896786688922624,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩]
def t12843 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (2,0) (.branch (2,3) (.branch (0,0) .done (.branch (1,0) .done (.branch (2,1) .done .done))) .done) .done) .done)))
def c15448 : Cut := ⟨15448,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f15448 : AnnotatedLeaf := [⟨⟨11922856727953152,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨54690251662439680,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨3503502745754880,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨1940982901780224,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩]
def t15448 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) (.branch (0,0) (.branch (2,3) (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done) .done) .done)) .done)
def c979 : Cut := ⟨979,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3094979016512442,3316048946263331),(-7479166181771017,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(0,1076360310941548)]⟩
def f979 : AnnotatedLeaf := [⟨⟨29516814550809344,[12, 0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17717898577690368,[6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14451247523388416,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7465899430002176,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1586259747997696,[1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1319474208039936,[12, 0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t979 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (2,3) .done (.branch (1,0) (.branch (2,0) (.branch (0,1) .done (.branch (0,3) (.branch (1,1) .done .done) .done)) .done) .done)) .done))
def c1136 : Cut := ⟨1136,[(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f1136 : AnnotatedLeaf := [⟨⟨10140720560344064,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26030129133354496,[5, 0, 6, 2, 7, 1, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6707504248753664,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨13420119015206144,[0, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1507106160183040,[2, 1, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14252014920086528,[0, 2, 1, 4, 5]⟩,.terminal⟩]
def t1136 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (0,1) .done (.branch (1,1) (.branch (0,0) .done (.branch (2,3) .done .done)) (.branch (0,0) (.branch (1,3) .done .done) .done))) .done))
def c1501 : Cut := ⟨1501,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11048768223070819,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]⟩
def f1501 : AnnotatedLeaf := [⟨⟨10445756550433536,[2, 1, 4, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15241606569261824,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12477454157318400,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨8075649771862784,[6, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1355427865356800,[6, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨24461699123694592,[2, 1, 11, 3, 8, 5, 12, 0, 9, 6]⟩,(.cut 4 9 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t1501 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,3) (.branch (1,1) (.branch (0,3) (.branch (2,1) .done (.branch (1,3) .done (.branch (2,0) .done .done))) .done) .done) .done)) .done)
def c366 : Cut := ⟨366,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16148199710641964,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]⟩
def f366 : AnnotatedLeaf := [⟨⟨13148016216314112,[12, 0, 9, 8, 2, 5, 10, 1, 11, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14754291115078144,[7, 12, 0, 8, 2, 5, 10, 1]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1265400762978816,[12, 0, 9, 8, 2, 5, 1, 7]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16390382176195584,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨733456435974656,[2, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9310396880862208,[12, 0, 9, 5, 1, 3, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2370702729990144,[1, 3, 7, 12, 0, 9, 8, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1191848500189184,[1, 7, 12, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12893099220345088,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t366 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (1,3) (.branch (0,0) .done (.branch (2,3) .done (.branch (0,1) .done .done))) .done) .done) (.branch (0,3) (.branch (2,3) .done .done) .done))
def c5355 : Cut := ⟨5355,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f5355 : AnnotatedLeaf := [⟨⟨23425298127583232,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨36216586843487232,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨12288923370120960,[6, 2, 7, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨126785696736512,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩]
def t5355 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,0) .done (.branch (1,1) .done (.branch (0,1) (.branch (0,0) (.branch (2,3) (.branch (2,1) .done .done) .done) (.branch (1,3) .done .done)) .done)))) .done)
def cuts : List Cut := [c12843,c15448,c979,c1136,c1501,c366,c5355]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12843,t12843,c12843.box),(f15448,t15448,c15448.box),(f979,t979,c979.box),(f1136,t1136,c1136.box),(f1501,t1501,c1501.box),(f366,t366,c366.box),(f5355,t5355,c5355.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12843 : FifthStrict.CornerKernel.rawCheck f12843 t12843 c12843.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12843 : StrictCut c12843 := physical c12843 f12843 t12843 check12843
theorem check15448 : FifthStrict.CornerKernel.rawCheck f15448 t15448 c15448.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15448 : StrictCut c15448 := physical c15448 f15448 t15448 check15448
theorem check979 : FifthStrict.CornerKernel.rawCheck f979 t979 c979.box = true := check_of_batch batchCheckOK 2 rfl
theorem area979 : StrictCut c979 := physical c979 f979 t979 check979
theorem check1136 : FifthStrict.CornerKernel.rawCheck f1136 t1136 c1136.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1136 : StrictCut c1136 := physical c1136 f1136 t1136 check1136
theorem check1501 : FifthStrict.CornerKernel.rawCheck f1501 t1501 c1501.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1501 : StrictCut c1501 := physical c1501 f1501 t1501 check1501
theorem check366 : FifthStrict.CornerKernel.rawCheck f366 t366 c366.box = true := check_of_batch batchCheckOK 5 rfl
theorem area366 : StrictCut c366 := physical c366 f366 t366 check366
theorem check5355 : FifthStrict.CornerKernel.rawCheck f5355 t5355 c5355.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5355 : StrictCut c5355 := physical c5355 f5355 t5355 check5355
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12843
  · exact area15448
  · exact area979
  · exact area1136
  · exact area1501
  · exact area366
  · exact area5355
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0234
