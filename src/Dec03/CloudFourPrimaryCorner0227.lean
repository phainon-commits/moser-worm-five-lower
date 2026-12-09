import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0227
def c16708 : Cut := ⟨16708,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f16708 : AnnotatedLeaf := [⟨⟨62329944174995456,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨4982337699851520,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨4745312163080960,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩]
def t16708 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (1,3) .done .done) .done) .done)))))
def c17506 : Cut := ⟨17506,[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6996342021120067),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f17506 : AnnotatedLeaf := [⟨⟨43922755129629696,[3, 5, 12, 0, 9, 6, 7]⟩,.terminal⟩,⟨⟨18921150176715264,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨9213688731582976,[5, 0, 9, 6, 7, 10, 3]⟩,.terminal⟩]
def t17506 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (1,0) (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) .done .done)))) .done) .done))
def c18472 : Cut := ⟨18472,[(61015300611245298,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4822797475135947),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f18472 : AnnotatedLeaf := [⟨⟨27324284436489984,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨33026644018285056,[4, 12, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨11706665583152896,[0, 2, 1, 5, 12]⟩,.terminal⟩]
def t18472 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)))) .done)
def c20256 : Cut := ⟨20256,[(61310060517579817,62489100142917890),(206921454246831877,208690013684838987),(1768559438007110,3537118876014220),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f20256 : AnnotatedLeaf := [⟨⟨48082933465764352,[0, 2, 3, 6, 12]⟩,.terminal⟩,⟨⟨14974225780278016,[0, 2, 10, 3, 4, 12]⟩,.terminal⟩,⟨⟨9000434791885568,[12, 0, 9, 7, 2, 10, 1, 6]⟩,.terminal⟩]
def t20256 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (1,1) (.branch (0,1) .done (.branch (0,0) (.branch (1,3) .done (.branch (0,3) .done .done)) .done)) .done)) .done)
def c20345 : Cut := ⟨20345,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,-213595281975047),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f20345 : AnnotatedLeaf := [⟨⟨35189003124710912,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨26601089833481984,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨10267501079735040,[9, 2, 10, 1, 8, 4, 12]⟩,.terminal⟩]
def t20345 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done (.branch (1,1) (.branch (0,1) (.branch (1,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done) .done)))
def c20577 : Cut := ⟨20577,[(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f20577 : AnnotatedLeaf := [⟨⟨25753637175419136,[2, 10, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨24391429176721920,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨21912527685786880,[10, 11, 4, 0, 6, 2]⟩,.terminal⟩]
def t20577 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,0) .done (.branch (1,3) (.branch (2,3) .done .done) .done))) .done)) .done)
def c946 : Cut := ⟨946,[(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-4305441243766195,-4036351166030808),(-5439393586742557,-4759469388399738),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-1345450388676937,-1076360310941549)]⟩
def f946 : AnnotatedLeaf := [⟨⟨30572072912916736,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨23735564045696256,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14911178109027584,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2838778970287360,[7, 1, 3, 5, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩]
def t946 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) (.branch (0,1) (.branch (1,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done) .done) .done)))
def c1123 : Cut := ⟨1123,[(56593902016227524,61310060517579817),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5112711476972357,-4978166438104664),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]⟩
def f1123 : AnnotatedLeaf := [⟨⟨33019448753834752,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨20360743286392320,[1, 5, 12, 0, 6, 2, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16190059384679680,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2487342613021184,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t1123 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (0,0) .done (.branch (0,3) (.branch (2,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done)) .done))))
def cuts : List Cut := [c16708,c17506,c18472,c20256,c20345,c20577,c946,c1123]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16708,t16708,c16708.box),(f17506,t17506,c17506.box),(f18472,t18472,c18472.box),(f20256,t20256,c20256.box),(f20345,t20345,c20345.box),(f20577,t20577,c20577.box),(f946,t946,c946.box),(f1123,t1123,c1123.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16708 : FifthStrict.CornerKernel.rawCheck f16708 t16708 c16708.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16708 : StrictCut c16708 := physical c16708 f16708 t16708 check16708
theorem check17506 : FifthStrict.CornerKernel.rawCheck f17506 t17506 c17506.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17506 : StrictCut c17506 := physical c17506 f17506 t17506 check17506
theorem check18472 : FifthStrict.CornerKernel.rawCheck f18472 t18472 c18472.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18472 : StrictCut c18472 := physical c18472 f18472 t18472 check18472
theorem check20256 : FifthStrict.CornerKernel.rawCheck f20256 t20256 c20256.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20256 : StrictCut c20256 := physical c20256 f20256 t20256 check20256
theorem check20345 : FifthStrict.CornerKernel.rawCheck f20345 t20345 c20345.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20345 : StrictCut c20345 := physical c20345 f20345 t20345 check20345
theorem check20577 : FifthStrict.CornerKernel.rawCheck f20577 t20577 c20577.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20577 : StrictCut c20577 := physical c20577 f20577 t20577 check20577
theorem check946 : FifthStrict.CornerKernel.rawCheck f946 t946 c946.box = true := check_of_batch batchCheckOK 6 rfl
theorem area946 : StrictCut c946 := physical c946 f946 t946 check946
theorem check1123 : FifthStrict.CornerKernel.rawCheck f1123 t1123 c1123.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1123 : StrictCut c1123 := physical c1123 f1123 t1123 check1123
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16708
  · exact area17506
  · exact area18472
  · exact area20256
  · exact area20345
  · exact area20577
  · exact area946
  · exact area1123
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0227
