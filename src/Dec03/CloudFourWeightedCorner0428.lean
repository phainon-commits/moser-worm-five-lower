import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0428
def c31146 : Cut := ⟨31146,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(0,1076360310941548)]⟩
def f31146 : AnnotatedLeaf := [⟨⟨5154116995485647,[2, 7, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7088066942817111,[4, 12, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19482343781604447,[2, 7, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6912155909026455,[2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20093342171075814,[2, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13327568237918459,[4, 0, 9, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t31146 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) .done .done))
def c31619 : Cut := ⟨31619,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2690900777353873,-1076360310941549)]⟩
def f31619 : AnnotatedLeaf := [⟨⟨12335339995874992,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8800596801979355,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24351444169632475,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3229954342921979,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16665762166342255,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6674496561176878,[6, 2, 7, 10, 1, 11, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t31619 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c31692 : Cut := ⟨31692,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]⟩
def f31692 : AnnotatedLeaf := [⟨⟨11141887402800390,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4596930213032419,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11060746444549683,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16466320525512052,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1214210524775581,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27577498927257808,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31692 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c31772 : Cut := ⟨31772,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-679924198342820,0),(-3229080932824647,0)]⟩
def f31772 : AnnotatedLeaf := [⟨⟨14516434160101652,[6, 2, 1, 11, 3, 5, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨4009449688275845,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨604470043509124,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨31937449551608375,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨664610104126713,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨20325180490306225,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31772 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c31937 : Cut := ⟨31937,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f31937 : AnnotatedLeaf := [⟨⟨9588237753936051,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4737236648263282,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10731516727481524,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10340547138153693,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20650844210099888,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16009211559993496,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t31937 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def c31964 : Cut := ⟨31964,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31964 : AnnotatedLeaf := [⟨⟨4375780408301505,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10700442466513420,[0, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22908974283421368,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨28740630821247143,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3140584767801251,[0, 9, 2, 10, 1, 3, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2191181290643247,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t31964 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done .done) .done)
def c32175 : Cut := ⟨32175,[(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f32175 : AnnotatedLeaf := [⟨⟨177125132192600,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨915841427755740,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21475996327900096,[0, 9, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26311926803952614,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13078808489764933,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10097895856361950,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t32175 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c32766 : Cut := ⟨32766,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-2152720621883098,-1614540466412324),(-8839014578456656,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f32766 : AnnotatedLeaf := [⟨⟨81596290187888,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7845458124642142,[2, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8035194056557057,[2, 7, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24155622421785663,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9047852428962786,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22891870715792396,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32766 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done .done))
def cuts : List Cut := [c31146,c31619,c31692,c31772,c31937,c31964,c32175,c32766]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31146,t31146,c31146.box),(f31619,t31619,c31619.box),(f31692,t31692,c31692.box),(f31772,t31772,c31772.box),(f31937,t31937,c31937.box),(f31964,t31964,c31964.box),(f32175,t32175,c32175.box),(f32766,t32766,c32766.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31146 : FifthStrict.CornerKernel.rawCheck f31146 t31146 c31146.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31146 : StrictCut c31146 := physical c31146 f31146 t31146 check31146
theorem check31619 : FifthStrict.CornerKernel.rawCheck f31619 t31619 c31619.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31619 : StrictCut c31619 := physical c31619 f31619 t31619 check31619
theorem check31692 : FifthStrict.CornerKernel.rawCheck f31692 t31692 c31692.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31692 : StrictCut c31692 := physical c31692 f31692 t31692 check31692
theorem check31772 : FifthStrict.CornerKernel.rawCheck f31772 t31772 c31772.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31772 : StrictCut c31772 := physical c31772 f31772 t31772 check31772
theorem check31937 : FifthStrict.CornerKernel.rawCheck f31937 t31937 c31937.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31937 : StrictCut c31937 := physical c31937 f31937 t31937 check31937
theorem check31964 : FifthStrict.CornerKernel.rawCheck f31964 t31964 c31964.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31964 : StrictCut c31964 := physical c31964 f31964 t31964 check31964
theorem check32175 : FifthStrict.CornerKernel.rawCheck f32175 t32175 c32175.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32175 : StrictCut c32175 := physical c32175 f32175 t32175 check32175
theorem check32766 : FifthStrict.CornerKernel.rawCheck f32766 t32766 c32766.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32766 : StrictCut c32766 := physical c32766 f32766 t32766 check32766
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31146
  · exact area31619
  · exact area31692
  · exact area31772
  · exact area31937
  · exact area31964
  · exact area32175
  · exact area32766
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0428
