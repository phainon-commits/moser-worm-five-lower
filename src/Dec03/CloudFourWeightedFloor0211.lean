import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0211
def c4790 : Cut := ⟨4790,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(-2719696793371279,0),(4305441243766194,5381801554707742),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f4790 : AnnotatedLeaf := [⟨⟨8739783579318264,[0, 8, 10, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨26280238756398495,[0, 2, 3, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨37037571702211176,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t4790 : CornerProof.Search := .done
def c4791 : Cut := ⟨4791,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f4791 : AnnotatedLeaf := [⟨⟨15398497077442638,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨1778225920568127,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨54880871039917169,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t4791 : CornerProof.Search := .done
def c4795 : Cut := ⟨4795,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-2719696793371279,0),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f4795 : AnnotatedLeaf := [⟨⟨13722221627626291,[0, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16303588520974237,[0, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨42031783889327407,[0, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t4795 : CornerProof.Search := .done
def c4803 : Cut := ⟨4803,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f4803 : AnnotatedLeaf := [⟨⟨15398497077442638,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨1778225920568127,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨54880871039917169,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t4803 : CornerProof.Search := .done
def c4819 : Cut := ⟨4819,[(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(5919981710178516,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f4819 : AnnotatedLeaf := [⟨⟨32448458701474027,[9, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨18222003913673030,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨21387131422780878,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t4819 : CornerProof.Search := .done
def c4830 : Cut := ⟨4830,[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4830 : AnnotatedLeaf := [⟨⟨28081407166389952,[0, 9, 8, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29277531594135773,[8, 3, 6, 12, 0, 2]⟩,(.rotate 1 .terminal)⟩,⟨⟨14698655277402209,[8, 3, 4, 12, 0, 2]⟩,(.rotate 1 .terminal)⟩]
def t4830 : CornerProof.Search := .done
def c4834 : Cut := ⟨4834,[(61310060517579817,63668139768255964),(208247873825337209,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17338067057741898),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4834 : AnnotatedLeaf := [⟨⟨1394987534619813,[0, 7, 8, 2, 3, 11, 4, 6, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨38607160695907600,[0, 7, 8, 2, 10, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32055445807400521,[0, 9, 8, 2, 3, 11, 4, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t4834 : CornerProof.Search := .done
def c4843 : Cut := ⟨4843,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4843 : AnnotatedLeaf := [⟨⟨18600142225452531,[0, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32226570127276831,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21230881685198572,[0, 9, 8, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t4843 : CornerProof.Search := .done
def c4869 : Cut := ⟨4869,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9351482512718867),(-1359848396685640,0),(-3447924889949416,-2152720621883098)]⟩
def f4869 : AnnotatedLeaf := [⟨⟨17858120359820496,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨21480034075182011,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨32719439602925428,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4869 : CornerProof.Search := .done
def c4870 : Cut := ⟨4870,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8818048790967371),(-5439393586742557,-4079545190056918),(-2152720621883098,-189753585835717)]⟩
def f4870 : AnnotatedLeaf := [⟨⟨4391527591063705,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨15032535739676552,[6, 2, 7, 1, 12, 0, 9]⟩,.terminal⟩,⟨⟨52633530707187677,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t4870 : CornerProof.Search := .done
def c4881 : Cut := ⟨4881,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f4881 : AnnotatedLeaf := [⟨⟨53512808690000755,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5736782050750924,[2, 7, 10, 1, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨12808003297176255,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t4881 : CornerProof.Search := .done
def c4882 : Cut := ⟨4882,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f4882 : AnnotatedLeaf := [⟨⟨53512808690000755,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5736782050750924,[2, 7, 10, 1, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨12808003297176255,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t4882 : CornerProof.Search := .done
def c4889 : Cut := ⟨4889,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f4889 : AnnotatedLeaf := [⟨⟨6035786832615370,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨28181108042932354,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨37840699162380210,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩]
def t4889 : CornerProof.Search := .done
def c4890 : Cut := ⟨4890,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9080350683056416,-8610882487532389),(-16262476637156650,-14958332363542032),(-10763603109415486,-9731806096930753),(-5439393586742557,-4079545190056918),(-2152720621883098,-1100588235784921)]⟩
def f4890 : AnnotatedLeaf := [⟨⟨8900802109861131,[0, 9, 6, 2, 1, 12]⟩,.terminal⟩,⟨⟨3285056713025188,[2, 10, 1, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨59871735215041615,[6, 2, 1, 4, 0, 9]⟩,.terminal⟩]
def t4890 : CornerProof.Search := .done
def c4898 : Cut := ⟨4898,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f4898 : AnnotatedLeaf := [⟨⟨30793824845726707,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8741359334784685,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32522409857416542,[2, 7, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4898 : CornerProof.Search := .done
def c4899 : Cut := ⟨4899,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f4899 : AnnotatedLeaf := [⟨⟨517714285554527,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33762726487009884,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37777153265363523,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t4899 : CornerProof.Search := .done
def c4922 : Cut := ⟨4922,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-6458161865649292,-4305441243766195),(-8499052479285246,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f4922 : AnnotatedLeaf := [⟨⟨32566112283797387,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36172851678660832,[9, 6, 2, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3318630075469716,[9, 6, 2, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t4922 : CornerProof.Search := .done
def c5003 : Cut := ⟨5003,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5003 : AnnotatedLeaf := [⟨⟨77781056674766,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨13574994127948749,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨58404818853304419,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t5003 : CornerProof.Search := .done
def cuts : List Cut := [c4790,c4791,c4795,c4803,c4819,c4830,c4834,c4843,c4869,c4870,c4881,c4882,c4889,c4890,c4898,c4899,c4922,c5003]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4790,t4790,c4790.box),(f4791,t4791,c4791.box),(f4795,t4795,c4795.box),(f4803,t4803,c4803.box),(f4819,t4819,c4819.box),(f4830,t4830,c4830.box),(f4834,t4834,c4834.box),(f4843,t4843,c4843.box),(f4869,t4869,c4869.box),(f4870,t4870,c4870.box),(f4881,t4881,c4881.box),(f4882,t4882,c4882.box),(f4889,t4889,c4889.box),(f4890,t4890,c4890.box),(f4898,t4898,c4898.box),(f4899,t4899,c4899.box),(f4922,t4922,c4922.box),(f5003,t5003,c5003.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4790 : FifthStrict.CornerKernel.rawCheck f4790 t4790 c4790.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4790 : StrictCut c4790 := physical c4790 f4790 t4790 check4790
theorem check4791 : FifthStrict.CornerKernel.rawCheck f4791 t4791 c4791.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4791 : StrictCut c4791 := physical c4791 f4791 t4791 check4791
theorem check4795 : FifthStrict.CornerKernel.rawCheck f4795 t4795 c4795.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4795 : StrictCut c4795 := physical c4795 f4795 t4795 check4795
theorem check4803 : FifthStrict.CornerKernel.rawCheck f4803 t4803 c4803.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4803 : StrictCut c4803 := physical c4803 f4803 t4803 check4803
theorem check4819 : FifthStrict.CornerKernel.rawCheck f4819 t4819 c4819.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4819 : StrictCut c4819 := physical c4819 f4819 t4819 check4819
theorem check4830 : FifthStrict.CornerKernel.rawCheck f4830 t4830 c4830.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4830 : StrictCut c4830 := physical c4830 f4830 t4830 check4830
theorem check4834 : FifthStrict.CornerKernel.rawCheck f4834 t4834 c4834.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4834 : StrictCut c4834 := physical c4834 f4834 t4834 check4834
theorem check4843 : FifthStrict.CornerKernel.rawCheck f4843 t4843 c4843.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4843 : StrictCut c4843 := physical c4843 f4843 t4843 check4843
theorem check4869 : FifthStrict.CornerKernel.rawCheck f4869 t4869 c4869.box = true := check_of_batch batchCheckOK 8 rfl
theorem area4869 : StrictCut c4869 := physical c4869 f4869 t4869 check4869
theorem check4870 : FifthStrict.CornerKernel.rawCheck f4870 t4870 c4870.box = true := check_of_batch batchCheckOK 9 rfl
theorem area4870 : StrictCut c4870 := physical c4870 f4870 t4870 check4870
theorem check4881 : FifthStrict.CornerKernel.rawCheck f4881 t4881 c4881.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4881 : StrictCut c4881 := physical c4881 f4881 t4881 check4881
theorem check4882 : FifthStrict.CornerKernel.rawCheck f4882 t4882 c4882.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4882 : StrictCut c4882 := physical c4882 f4882 t4882 check4882
theorem check4889 : FifthStrict.CornerKernel.rawCheck f4889 t4889 c4889.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4889 : StrictCut c4889 := physical c4889 f4889 t4889 check4889
theorem check4890 : FifthStrict.CornerKernel.rawCheck f4890 t4890 c4890.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4890 : StrictCut c4890 := physical c4890 f4890 t4890 check4890
theorem check4898 : FifthStrict.CornerKernel.rawCheck f4898 t4898 c4898.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4898 : StrictCut c4898 := physical c4898 f4898 t4898 check4898
theorem check4899 : FifthStrict.CornerKernel.rawCheck f4899 t4899 c4899.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4899 : StrictCut c4899 := physical c4899 f4899 t4899 check4899
theorem check4922 : FifthStrict.CornerKernel.rawCheck f4922 t4922 c4922.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4922 : StrictCut c4922 := physical c4922 f4922 t4922 check4922
theorem check5003 : FifthStrict.CornerKernel.rawCheck f5003 t5003 c5003.box = true := check_of_batch batchCheckOK 17 rfl
theorem area5003 : StrictCut c5003 := physical c5003 f5003 t5003 check5003
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4790
  · exact area4791
  · exact area4795
  · exact area4803
  · exact area4819
  · exact area4830
  · exact area4834
  · exact area4843
  · exact area4869
  · exact area4870
  · exact area4881
  · exact area4882
  · exact area4889
  · exact area4890
  · exact area4898
  · exact area4899
  · exact area4922
  · exact area5003
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0211
