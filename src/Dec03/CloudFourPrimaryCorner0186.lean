import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0186
def c893 : Cut := ⟨893,[(60131020892241743,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-2039772595028460,-1699810495857050),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]⟩
def f893 : AnnotatedLeaf := [⟨⟨36504544596249600,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17239357729479424,[12, 0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15244762788999936,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3068928923198976,[10, 1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t893 : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (2,0) (.branch (0,0) .done (.branch (2,3) .done .done)) .done) .done) .done)
def c948 : Cut := ⟨948,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-4305441243766195,-4170896204898502),(-4079545190056918,-3399620991714099),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1345450388676937,-1076360310941549)]⟩
def f948 : AnnotatedLeaf := [⟨⟨35683884064536320,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14120365180503552,[7, 1, 11, 8, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12769977883503360,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨9483366909384704,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩]
def t948 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) .done (.branch (0,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)))
def c954 : Cut := ⟨954,[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-4222489982661613,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-935230468986684),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f954 : AnnotatedLeaf := [⟨⟨42658548752514304,[0, 9, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨8059907208415232,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨7693548115088128,[9, 2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨13645589961910272,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t954 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done) .done))
def c1115 : Cut := ⟨1115,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,1359848396685639),(-6249890919297707,-4305441243766195),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f1115 : AnnotatedLeaf := [⟨⟨7890984491096832,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2714296318395392,[6, 2, 1, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨56393016526516480,[6, 2, 7, 1, 3, 8, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5059296701919232,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩]
def t1115 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (0,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done) .done)
def c1420 : Cut := ⟨1420,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f1420 : AnnotatedLeaf := [⟨⟨51573416313012736,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1851883458463232,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10379063430693888,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨8253230835758080,[6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t1420 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done))
def c1441 : Cut := ⟨1441,[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-7534522176590841,-7265432098855454),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f1441 : AnnotatedLeaf := [⟨⟨23308349066332928,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨20302000059787520,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14894372233602560,[6, 2, 7, 10, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13552872678204928,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩]
def t1441 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done (.branch (0,0) .done (.branch (1,0) (.branch (0,3) .done .done) .done))) .done)
def c1462 : Cut := ⟨1462,[(70742377520284405,71331897332953441),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8073068384639327,-6458161865649292),(-12238635570170754,-11558711371827934),(-8341792409797002,-8072702332061615),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f1462 : AnnotatedLeaf := [⟨⟨28187404787477248,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨944794427122688,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨16716929028802304,[6, 2, 1, 8, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26208465794525696,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t1462 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (1,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done) .done))
def c1552 : Cut := ⟨1552,[(71037137426618923,71331897332953441),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-13598483966856393,-13258521867684984),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f1552 : AnnotatedLeaf := [⟨⟨37805077329606912,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨488003365155584,[6, 2, 7, 1, 4, 0]⟩,.terminal⟩,⟨⟨26209681705994496,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨7554831637170944,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩]
def t1552 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done (.branch (1,0) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)))
def cuts : List Cut := [c893,c948,c954,c1115,c1420,c1441,c1462,c1552]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f893,t893,c893.box),(f948,t948,c948.box),(f954,t954,c954.box),(f1115,t1115,c1115.box),(f1420,t1420,c1420.box),(f1441,t1441,c1441.box),(f1462,t1462,c1462.box),(f1552,t1552,c1552.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check893 : FifthStrict.CornerKernel.rawCheck f893 t893 c893.box = true := check_of_batch batchCheckOK 0 rfl
theorem area893 : StrictCut c893 := physical c893 f893 t893 check893
theorem check948 : FifthStrict.CornerKernel.rawCheck f948 t948 c948.box = true := check_of_batch batchCheckOK 1 rfl
theorem area948 : StrictCut c948 := physical c948 f948 t948 check948
theorem check954 : FifthStrict.CornerKernel.rawCheck f954 t954 c954.box = true := check_of_batch batchCheckOK 2 rfl
theorem area954 : StrictCut c954 := physical c954 f954 t954 check954
theorem check1115 : FifthStrict.CornerKernel.rawCheck f1115 t1115 c1115.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1115 : StrictCut c1115 := physical c1115 f1115 t1115 check1115
theorem check1420 : FifthStrict.CornerKernel.rawCheck f1420 t1420 c1420.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1420 : StrictCut c1420 := physical c1420 f1420 t1420 check1420
theorem check1441 : FifthStrict.CornerKernel.rawCheck f1441 t1441 c1441.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1441 : StrictCut c1441 := physical c1441 f1441 t1441 check1441
theorem check1462 : FifthStrict.CornerKernel.rawCheck f1462 t1462 c1462.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1462 : StrictCut c1462 := physical c1462 f1462 t1462 check1462
theorem check1552 : FifthStrict.CornerKernel.rawCheck f1552 t1552 c1552.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1552 : StrictCut c1552 := physical c1552 f1552 t1552 check1552
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area893
  · exact area948
  · exact area954
  · exact area1115
  · exact area1420
  · exact area1441
  · exact area1462
  · exact area1552
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0186
