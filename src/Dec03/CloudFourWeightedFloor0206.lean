import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0206
def c4119 : Cut := ⟨4119,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f4119 : AnnotatedLeaf := [⟨⟨15093340141185295,[9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨873788903231792,[9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨56090464993510847,[9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t4119 : CornerProof.Search := .done
def c4124 : Cut := ⟨4124,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f4124 : AnnotatedLeaf := [⟨⟨34012300812251708,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨26092246880587163,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨11953046345089063,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩]
def t4124 : CornerProof.Search := .done
def c4174 : Cut := ⟨4174,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f4174 : AnnotatedLeaf := [⟨⟨26219343748368170,[0, 6, 2, 7, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨25648651134409889,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨20189599155149875,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t4174 : CornerProof.Search := .done
def c4186 : Cut := ⟨4186,[(70742377520284405,73100456770960552),(344205880622133796,344426950551884685),(5305678314021330,7074237752028440),(-11898673470999344,-11558711371827934),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f4186 : AnnotatedLeaf := [⟨⟨32399372668518285,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨37493226096670162,[6, 2, 7, 1, 11, 5, 4, 0, 9]⟩,.terminal⟩,⟨⟨2164995272739487,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t4186 : CornerProof.Search := .done
def c4199 : Cut := ⟨4199,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f4199 : AnnotatedLeaf := [⟨⟨5567256688886316,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨3979198397089248,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨62511138951952371,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩]
def t4199 : CornerProof.Search := .done
def c4213 : Cut := ⟨4213,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4213 : AnnotatedLeaf := [⟨⟨15064987222406968,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8284736414204235,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨48707870401316732,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t4213 : CornerProof.Search := .done
def c4216 : Cut := ⟨4216,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8799431270395792),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4216 : AnnotatedLeaf := [⟨⟨28670024928168728,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29786727693055429,[0, 6, 2, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13600841416703777,[6, 2, 7, 10, 1, 5, 0]⟩,.terminal⟩]
def t4216 : CornerProof.Search := .done
def c4217 : Cut := ⟨4217,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4217 : AnnotatedLeaf := [⟨⟨9451986499327930,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨19892804661889162,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42712802876710843,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩]
def t4217 : CornerProof.Search := .done
def c4220 : Cut := ⟨4220,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4220 : AnnotatedLeaf := [⟨⟨5848343923683454,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25995865262967663,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨40213384851276818,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4220 : CornerProof.Search := .done
def c4230 : Cut := ⟨4230,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4230 : AnnotatedLeaf := [⟨⟨28872993559850601,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12108703946703743,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨31075896531373591,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t4230 : CornerProof.Search := .done
def c4234 : Cut := ⟨4234,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4234 : AnnotatedLeaf := [⟨⟨28872993559850601,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12108703946703743,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨31075896531373591,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t4234 : CornerProof.Search := .done
def c4235 : Cut := ⟨4235,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4235 : AnnotatedLeaf := [⟨⟨15064987222406968,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8284736414204235,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨48707870401316732,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t4235 : CornerProof.Search := .done
def c4246 : Cut := ⟨4246,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f4246 : AnnotatedLeaf := [⟨⟨1022172424786446,[9, 6, 2, 7, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨47844027366529856,[9, 6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23191394246611632,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t4246 : CornerProof.Search := .done
def c4247 : Cut := ⟨4247,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f4247 : AnnotatedLeaf := [⟨⟨6429271814471664,[9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29513413857601187,[9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36114908365855083,[12, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t4247 : CornerProof.Search := .done
def c4252 : Cut := ⟨4252,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4252 : AnnotatedLeaf := [⟨⟨26641786797735076,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20840044753901365,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨24575762486291494,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t4252 : CornerProof.Search := .done
def c4254 : Cut := ⟨4254,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4254 : AnnotatedLeaf := [⟨⟨5958923867782028,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21910039857273573,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨44188630312872333,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4254 : CornerProof.Search := .done
def c4255 : Cut := ⟨4255,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f4255 : AnnotatedLeaf := [⟨⟨5958923867782028,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21910039857273573,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨44188630312872333,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4255 : CornerProof.Search := .done
def c4259 : Cut := ⟨4259,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f4259 : AnnotatedLeaf := [⟨⟨48215633495444234,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18628349837785374,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5213610704698327,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 12 true) .terminal .terminal))⟩]
def t4259 : CornerProof.Search := .done
def cuts : List Cut := [c4119,c4124,c4174,c4186,c4199,c4213,c4216,c4217,c4220,c4230,c4234,c4235,c4246,c4247,c4252,c4254,c4255,c4259]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4119,t4119,c4119.box),(f4124,t4124,c4124.box),(f4174,t4174,c4174.box),(f4186,t4186,c4186.box),(f4199,t4199,c4199.box),(f4213,t4213,c4213.box),(f4216,t4216,c4216.box),(f4217,t4217,c4217.box),(f4220,t4220,c4220.box),(f4230,t4230,c4230.box),(f4234,t4234,c4234.box),(f4235,t4235,c4235.box),(f4246,t4246,c4246.box),(f4247,t4247,c4247.box),(f4252,t4252,c4252.box),(f4254,t4254,c4254.box),(f4255,t4255,c4255.box),(f4259,t4259,c4259.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4119 : FifthStrict.CornerKernel.rawCheck f4119 t4119 c4119.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4119 : StrictCut c4119 := physical c4119 f4119 t4119 check4119
theorem check4124 : FifthStrict.CornerKernel.rawCheck f4124 t4124 c4124.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4124 : StrictCut c4124 := physical c4124 f4124 t4124 check4124
theorem check4174 : FifthStrict.CornerKernel.rawCheck f4174 t4174 c4174.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4174 : StrictCut c4174 := physical c4174 f4174 t4174 check4174
theorem check4186 : FifthStrict.CornerKernel.rawCheck f4186 t4186 c4186.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4186 : StrictCut c4186 := physical c4186 f4186 t4186 check4186
theorem check4199 : FifthStrict.CornerKernel.rawCheck f4199 t4199 c4199.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4199 : StrictCut c4199 := physical c4199 f4199 t4199 check4199
theorem check4213 : FifthStrict.CornerKernel.rawCheck f4213 t4213 c4213.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4213 : StrictCut c4213 := physical c4213 f4213 t4213 check4213
theorem check4216 : FifthStrict.CornerKernel.rawCheck f4216 t4216 c4216.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4216 : StrictCut c4216 := physical c4216 f4216 t4216 check4216
theorem check4217 : FifthStrict.CornerKernel.rawCheck f4217 t4217 c4217.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4217 : StrictCut c4217 := physical c4217 f4217 t4217 check4217
theorem check4220 : FifthStrict.CornerKernel.rawCheck f4220 t4220 c4220.box = true := check_of_batch batchCheckOK 8 rfl
theorem area4220 : StrictCut c4220 := physical c4220 f4220 t4220 check4220
theorem check4230 : FifthStrict.CornerKernel.rawCheck f4230 t4230 c4230.box = true := check_of_batch batchCheckOK 9 rfl
theorem area4230 : StrictCut c4230 := physical c4230 f4230 t4230 check4230
theorem check4234 : FifthStrict.CornerKernel.rawCheck f4234 t4234 c4234.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4234 : StrictCut c4234 := physical c4234 f4234 t4234 check4234
theorem check4235 : FifthStrict.CornerKernel.rawCheck f4235 t4235 c4235.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4235 : StrictCut c4235 := physical c4235 f4235 t4235 check4235
theorem check4246 : FifthStrict.CornerKernel.rawCheck f4246 t4246 c4246.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4246 : StrictCut c4246 := physical c4246 f4246 t4246 check4246
theorem check4247 : FifthStrict.CornerKernel.rawCheck f4247 t4247 c4247.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4247 : StrictCut c4247 := physical c4247 f4247 t4247 check4247
theorem check4252 : FifthStrict.CornerKernel.rawCheck f4252 t4252 c4252.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4252 : StrictCut c4252 := physical c4252 f4252 t4252 check4252
theorem check4254 : FifthStrict.CornerKernel.rawCheck f4254 t4254 c4254.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4254 : StrictCut c4254 := physical c4254 f4254 t4254 check4254
theorem check4255 : FifthStrict.CornerKernel.rawCheck f4255 t4255 c4255.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4255 : StrictCut c4255 := physical c4255 f4255 t4255 check4255
theorem check4259 : FifthStrict.CornerKernel.rawCheck f4259 t4259 c4259.box = true := check_of_batch batchCheckOK 17 rfl
theorem area4259 : StrictCut c4259 := physical c4259 f4259 t4259 check4259
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4119
  · exact area4124
  · exact area4174
  · exact area4186
  · exact area4199
  · exact area4213
  · exact area4216
  · exact area4217
  · exact area4220
  · exact area4230
  · exact area4234
  · exact area4235
  · exact area4246
  · exact area4247
  · exact area4252
  · exact area4254
  · exact area4255
  · exact area4259
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0206
