import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0330
def c16540 : Cut := ⟨16540,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f16540 : AnnotatedLeaf := [⟨⟨3423728598389825,[2, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21663835415519820,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23242090415763216,[2, 7, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23727939608255073,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t16540 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c16581 : Cut := ⟨16581,[(0,9432317002704587),(309497901651244261,311266461089251372),(0,14148475504056880),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]⟩
def f16581 : AnnotatedLeaf := [⟨⟨19895564251568032,[0, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23379953022289212,[0, 7, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16778833501754691,[9, 7, 10, 1, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12003243262315999,[9, 7, 1, 11, 5]⟩,.terminal⟩]
def t16581 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c16646 : Cut := ⟨16646,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f16646 : AnnotatedLeaf := [⟨⟨23820941846684977,[0, 9, 6, 7, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6308575422824304,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16266807098652354,[0, 9, 6, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25661269669766299,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t16646 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done .done) .done)
def c16666 : Cut := ⟨16666,[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-12710399700784814,-10763603109415486),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f16666 : AnnotatedLeaf := [⟨⟨28953986468618406,[2, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9953241038917585,[0, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5726035531017331,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27424330999374611,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t16666 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done .done))
def c16667 : Cut := ⟨16667,[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f16667 : AnnotatedLeaf := [⟨⟨28953986468618406,[2, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9953241038917585,[0, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5726035531017331,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27424330999374611,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t16667 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done .done))
def c16704 : Cut := ⟨16704,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16704 : AnnotatedLeaf := [⟨⟨7814778883373875,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7905390947679211,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40609434685708946,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨15727989521165902,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t16704 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
def c16753 : Cut := ⟨16753,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16753 : AnnotatedLeaf := [⟨⟨11367600383050126,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8781435606860759,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨4989418123327293,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨46919139924689755,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t16753 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c16784 : Cut := ⟨16784,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f16784 : AnnotatedLeaf := [⟨⟨7287312315227475,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal)))⟩,⟨⟨17650927611248500,[6, 2, 7, 10, 1, 5, 4, 0]⟩,(.rotate 7 .terminal)⟩,⟨⟨30605573876899462,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16513780234552496,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t16784 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c16540,c16581,c16646,c16666,c16667,c16704,c16753,c16784]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16540,t16540,c16540.box),(f16581,t16581,c16581.box),(f16646,t16646,c16646.box),(f16666,t16666,c16666.box),(f16667,t16667,c16667.box),(f16704,t16704,c16704.box),(f16753,t16753,c16753.box),(f16784,t16784,c16784.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16540 : FifthStrict.CornerKernel.rawCheck f16540 t16540 c16540.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16540 : StrictCut c16540 := physical c16540 f16540 t16540 check16540
theorem check16581 : FifthStrict.CornerKernel.rawCheck f16581 t16581 c16581.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16581 : StrictCut c16581 := physical c16581 f16581 t16581 check16581
theorem check16646 : FifthStrict.CornerKernel.rawCheck f16646 t16646 c16646.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16646 : StrictCut c16646 := physical c16646 f16646 t16646 check16646
theorem check16666 : FifthStrict.CornerKernel.rawCheck f16666 t16666 c16666.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16666 : StrictCut c16666 := physical c16666 f16666 t16666 check16666
theorem check16667 : FifthStrict.CornerKernel.rawCheck f16667 t16667 c16667.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16667 : StrictCut c16667 := physical c16667 f16667 t16667 check16667
theorem check16704 : FifthStrict.CornerKernel.rawCheck f16704 t16704 c16704.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16704 : StrictCut c16704 := physical c16704 f16704 t16704 check16704
theorem check16753 : FifthStrict.CornerKernel.rawCheck f16753 t16753 c16753.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16753 : StrictCut c16753 := physical c16753 f16753 t16753 check16753
theorem check16784 : FifthStrict.CornerKernel.rawCheck f16784 t16784 c16784.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16784 : StrictCut c16784 := physical c16784 f16784 t16784 check16784
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16540
  · exact area16581
  · exact area16646
  · exact area16666
  · exact area16667
  · exact area16704
  · exact area16753
  · exact area16784
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0330
