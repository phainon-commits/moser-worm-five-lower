import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0200
def c3532 : Cut := ⟨3532,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3532 : AnnotatedLeaf := [⟨⟨28487709775525636,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨21651423948943775,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨21918460313458524,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t3532 : CornerProof.Search := .done
def c3537 : Cut := ⟨3537,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3537 : AnnotatedLeaf := [⟨⟨199519839786054,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨36249820646250791,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨35608253551891090,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t3537 : CornerProof.Search := .done
def c3538 : Cut := ⟨3538,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3538 : AnnotatedLeaf := [⟨⟨199519839786054,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨36249820646250791,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨35608253551891090,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t3538 : CornerProof.Search := .done
def c3554 : Cut := ⟨3554,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,1768559438007110),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3554 : AnnotatedLeaf := [⟨⟨26988112212997468,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨35350038082667493,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9719443742262974,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t3554 : CornerProof.Search := .done
def c3555 : Cut := ⟨3555,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,1768559438007110),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3555 : AnnotatedLeaf := [⟨⟨3077544965484387,[12, 0, 6, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨46913888799581835,[12, 0, 6, 2, 7, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨22066160272861712,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t3555 : CornerProof.Search := .done
def c3557 : Cut := ⟨3557,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,1768559438007110),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3557 : AnnotatedLeaf := [⟨⟨6400421394970759,[12, 0, 9, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10755406702208859,[12, 0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨54901765940748317,[0, 6, 2, 7, 1, 8, 4, 12]⟩,.terminal⟩]
def t3557 : CornerProof.Search := .done
def c3565 : Cut := ⟨3565,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3565 : AnnotatedLeaf := [⟨⟨2631185424195541,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7427177186119004,[0, 6, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨61999231427613390,[6, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩]
def t3565 : CornerProof.Search := .done
def c3568 : Cut := ⟨3568,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3568 : AnnotatedLeaf := [⟨⟨1273005485071053,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨20654745408241102,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨50129843144615780,[6, 2, 7, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t3568 : CornerProof.Search := .done
def c3569 : Cut := ⟨3569,[(70152857707615368,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3569 : AnnotatedLeaf := [⟨⟨28837393692851551,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33849593972443239,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨9370606372633145,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t3569 : CornerProof.Search := .done
def c3572 : Cut := ⟨3572,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f3572 : AnnotatedLeaf := [⟨⟨985409431919658,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14902065362575183,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨56170119243433094,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t3572 : CornerProof.Search := .done
def c3573 : Cut := ⟨3573,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f3573 : AnnotatedLeaf := [⟨⟨985409431919658,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14902065362575183,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨56170119243433094,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t3573 : CornerProof.Search := .done
def c3579 : Cut := ⟨3579,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f3579 : AnnotatedLeaf := [⟨⟨45459730595157025,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15693432700949956,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10904430741820954,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t3579 : CornerProof.Search := .done
def c3595 : Cut := ⟨3595,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3595 : AnnotatedLeaf := [⟨⟨17366581571760997,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨26361163830016324,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28329848636150613,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t3595 : CornerProof.Search := .done
def c3606 : Cut := ⟨3606,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3606 : AnnotatedLeaf := [⟨⟨4515832124534374,[0, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13210267698196749,[0, 9, 2, 7, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨54331494215196811,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t3606 : CornerProof.Search := .done
def c3611 : Cut := ⟨3611,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3611 : AnnotatedLeaf := [⟨⟨25909954210278019,[0, 9, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11928286346996074,[0, 9, 2, 7, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨34219353480653841,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t3611 : CornerProof.Search := .done
def c3632 : Cut := ⟨3632,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3632 : AnnotatedLeaf := [⟨⟨26093734365499401,[2, 7, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13147183855542745,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32816675816885789,[2, 7, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t3632 : CornerProof.Search := .done
def c3647 : Cut := ⟨3647,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3647 : AnnotatedLeaf := [⟨⟨27174095844558828,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2167452652868963,[0, 9, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42716045540500144,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t3647 : CornerProof.Search := .done
def c3651 : Cut := ⟨3651,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3651 : AnnotatedLeaf := [⟨⟨2914378614236032,[0, 9, 8, 5, 1, 11, 7, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨45484384380381161,[0, 9, 8, 5, 1, 7]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23658831043310742,[0, 8, 5, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t3651 : CornerProof.Search := .done
def cuts : List Cut := [c3532,c3537,c3538,c3554,c3555,c3557,c3565,c3568,c3569,c3572,c3573,c3579,c3595,c3606,c3611,c3632,c3647,c3651]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3532,t3532,c3532.box),(f3537,t3537,c3537.box),(f3538,t3538,c3538.box),(f3554,t3554,c3554.box),(f3555,t3555,c3555.box),(f3557,t3557,c3557.box),(f3565,t3565,c3565.box),(f3568,t3568,c3568.box),(f3569,t3569,c3569.box),(f3572,t3572,c3572.box),(f3573,t3573,c3573.box),(f3579,t3579,c3579.box),(f3595,t3595,c3595.box),(f3606,t3606,c3606.box),(f3611,t3611,c3611.box),(f3632,t3632,c3632.box),(f3647,t3647,c3647.box),(f3651,t3651,c3651.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3532 : FifthStrict.CornerKernel.rawCheck f3532 t3532 c3532.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3532 : StrictCut c3532 := physical c3532 f3532 t3532 check3532
theorem check3537 : FifthStrict.CornerKernel.rawCheck f3537 t3537 c3537.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3537 : StrictCut c3537 := physical c3537 f3537 t3537 check3537
theorem check3538 : FifthStrict.CornerKernel.rawCheck f3538 t3538 c3538.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3538 : StrictCut c3538 := physical c3538 f3538 t3538 check3538
theorem check3554 : FifthStrict.CornerKernel.rawCheck f3554 t3554 c3554.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3554 : StrictCut c3554 := physical c3554 f3554 t3554 check3554
theorem check3555 : FifthStrict.CornerKernel.rawCheck f3555 t3555 c3555.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3555 : StrictCut c3555 := physical c3555 f3555 t3555 check3555
theorem check3557 : FifthStrict.CornerKernel.rawCheck f3557 t3557 c3557.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3557 : StrictCut c3557 := physical c3557 f3557 t3557 check3557
theorem check3565 : FifthStrict.CornerKernel.rawCheck f3565 t3565 c3565.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3565 : StrictCut c3565 := physical c3565 f3565 t3565 check3565
theorem check3568 : FifthStrict.CornerKernel.rawCheck f3568 t3568 c3568.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3568 : StrictCut c3568 := physical c3568 f3568 t3568 check3568
theorem check3569 : FifthStrict.CornerKernel.rawCheck f3569 t3569 c3569.box = true := check_of_batch batchCheckOK 8 rfl
theorem area3569 : StrictCut c3569 := physical c3569 f3569 t3569 check3569
theorem check3572 : FifthStrict.CornerKernel.rawCheck f3572 t3572 c3572.box = true := check_of_batch batchCheckOK 9 rfl
theorem area3572 : StrictCut c3572 := physical c3572 f3572 t3572 check3572
theorem check3573 : FifthStrict.CornerKernel.rawCheck f3573 t3573 c3573.box = true := check_of_batch batchCheckOK 10 rfl
theorem area3573 : StrictCut c3573 := physical c3573 f3573 t3573 check3573
theorem check3579 : FifthStrict.CornerKernel.rawCheck f3579 t3579 c3579.box = true := check_of_batch batchCheckOK 11 rfl
theorem area3579 : StrictCut c3579 := physical c3579 f3579 t3579 check3579
theorem check3595 : FifthStrict.CornerKernel.rawCheck f3595 t3595 c3595.box = true := check_of_batch batchCheckOK 12 rfl
theorem area3595 : StrictCut c3595 := physical c3595 f3595 t3595 check3595
theorem check3606 : FifthStrict.CornerKernel.rawCheck f3606 t3606 c3606.box = true := check_of_batch batchCheckOK 13 rfl
theorem area3606 : StrictCut c3606 := physical c3606 f3606 t3606 check3606
theorem check3611 : FifthStrict.CornerKernel.rawCheck f3611 t3611 c3611.box = true := check_of_batch batchCheckOK 14 rfl
theorem area3611 : StrictCut c3611 := physical c3611 f3611 t3611 check3611
theorem check3632 : FifthStrict.CornerKernel.rawCheck f3632 t3632 c3632.box = true := check_of_batch batchCheckOK 15 rfl
theorem area3632 : StrictCut c3632 := physical c3632 f3632 t3632 check3632
theorem check3647 : FifthStrict.CornerKernel.rawCheck f3647 t3647 c3647.box = true := check_of_batch batchCheckOK 16 rfl
theorem area3647 : StrictCut c3647 := physical c3647 f3647 t3647 check3647
theorem check3651 : FifthStrict.CornerKernel.rawCheck f3651 t3651 c3651.box = true := check_of_batch batchCheckOK 17 rfl
theorem area3651 : StrictCut c3651 := physical c3651 f3651 t3651 check3651
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3532
  · exact area3537
  · exact area3538
  · exact area3554
  · exact area3555
  · exact area3557
  · exact area3565
  · exact area3568
  · exact area3569
  · exact area3572
  · exact area3573
  · exact area3579
  · exact area3595
  · exact area3606
  · exact area3611
  · exact area3632
  · exact area3647
  · exact area3651
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0200
