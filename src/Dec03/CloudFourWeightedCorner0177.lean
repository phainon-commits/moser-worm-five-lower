import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0177
def c29594 : Cut := ⟨29594,[(61310060517579817,63668139768255964),(334257733783343802,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f29594 : AnnotatedLeaf := [⟨⟨13474301652147985,[2, 7, 1, 11, 8, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨663919648924561,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨12400953924024626,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨24753683447306333,[2, 7, 1, 11, 5, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨20764735365524429,[2, 10, 1, 11, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t29594 : CornerProof.Search := (.branch (2,1) .done .done)
def c29603 : Cut := ⟨29603,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f29603 : AnnotatedLeaf := [⟨⟨14746777269508999,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3879597792657041,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22971183815168543,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15028140844897908,[0, 9, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15431894315695443,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t29603 : CornerProof.Search := (.branch (2,1) .done .done)
def c29683 : Cut := ⟨29683,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,10611356628042660),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29683 : AnnotatedLeaf := [⟨⟨18366618244558172,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20789559957749734,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21647038264299382,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨569978666746574,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10684398904574070,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t29683 : CornerProof.Search := (.branch (1,3) .done .done)
def c29760 : Cut := ⟨29760,[(56593902016227524,61310060517579817),(318340698841279812,321877817717294032),(0,7074237752028440),(9518938776799473,10878787173485113),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29760 : AnnotatedLeaf := [⟨⟨5413345481660440,[0, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3909215913735208,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21033042928048380,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨543103562097906,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨41158886152386000,[0, 9, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t29760 : CornerProof.Search := (.branch (1,0) .done .done)
def c29894 : Cut := ⟨29894,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-11549069795529681,-4305441243766195),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def f29894 : AnnotatedLeaf := [⟨⟨7677852376915098,[4, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28260643542290914,[2, 7, 10, 1, 4, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20560786361401696,[4, 9, 6, 2, 1, 8]⟩,(.cut 2 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10720537250540908,[2, 7, 1, 11, 5, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4837774506779317,[2, 10, 1, 5, 9]⟩,.terminal⟩]
def t29894 : CornerProof.Search := (.branch (2,1) .done .done)
def c30008 : Cut := ⟨30008,[(73100456770960552,75458536021636699),(351943328163414903,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f30008 : AnnotatedLeaf := [⟨⟨16540084066622507,[4, 9, 6, 2, 7, 1, 11, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨11441686254245034,[0, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3959923062741696,[2, 7, 10, 1, 3, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23976993567565056,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16138907086753640,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.rotate 7 .terminal)⟩]
def t30008 : CornerProof.Search := (.branch (2,0) .done .done)
def c30035 : Cut := ⟨30035,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f30035 : AnnotatedLeaf := [⟨⟨6938168058893969,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20330879545749564,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨5317420189422501,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13031622379974353,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26439503863887547,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30035 : CornerProof.Search := (.branch (1,0) .done .done)
def c30166 : Cut := ⟨30166,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-4305441243766195),(2719696793371278,4079545190056917),(-4305441243766195,0)]⟩
def f30166 : AnnotatedLeaf := [⟨⟨25423598839097999,[0, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9561569166325019,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19307421666234368,[0, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2670206124576554,[0, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15094798241693993,[0, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30166 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c29594,c29603,c29683,c29760,c29894,c30008,c30035,c30166]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29594,t29594,c29594.box),(f29603,t29603,c29603.box),(f29683,t29683,c29683.box),(f29760,t29760,c29760.box),(f29894,t29894,c29894.box),(f30008,t30008,c30008.box),(f30035,t30035,c30035.box),(f30166,t30166,c30166.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29594 : FifthStrict.CornerKernel.rawCheck f29594 t29594 c29594.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29594 : StrictCut c29594 := physical c29594 f29594 t29594 check29594
theorem check29603 : FifthStrict.CornerKernel.rawCheck f29603 t29603 c29603.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29603 : StrictCut c29603 := physical c29603 f29603 t29603 check29603
theorem check29683 : FifthStrict.CornerKernel.rawCheck f29683 t29683 c29683.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29683 : StrictCut c29683 := physical c29683 f29683 t29683 check29683
theorem check29760 : FifthStrict.CornerKernel.rawCheck f29760 t29760 c29760.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29760 : StrictCut c29760 := physical c29760 f29760 t29760 check29760
theorem check29894 : FifthStrict.CornerKernel.rawCheck f29894 t29894 c29894.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29894 : StrictCut c29894 := physical c29894 f29894 t29894 check29894
theorem check30008 : FifthStrict.CornerKernel.rawCheck f30008 t30008 c30008.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30008 : StrictCut c30008 := physical c30008 f30008 t30008 check30008
theorem check30035 : FifthStrict.CornerKernel.rawCheck f30035 t30035 c30035.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30035 : StrictCut c30035 := physical c30035 f30035 t30035 check30035
theorem check30166 : FifthStrict.CornerKernel.rawCheck f30166 t30166 c30166.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30166 : StrictCut c30166 := physical c30166 f30166 t30166 check30166
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29594
  · exact area29603
  · exact area29683
  · exact area29760
  · exact area29894
  · exact area30008
  · exact area30035
  · exact area30166
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0177
