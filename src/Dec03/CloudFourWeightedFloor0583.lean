import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0583
def c33499 : Cut := ⟨33499,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-11558711371827934,-11218749272656524),(-8879972565267777,-8610882487532389),(-12578597669342164,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098)]⟩
def f33499 : AnnotatedLeaf := [⟨⟨11428177173317002,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10669940620402413,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨40828941130972518,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩,⟨⟨9130535113236001,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩]
def t33499 : CornerProof.Search := .done
def c33501 : Cut := ⟨33501,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f33501 : AnnotatedLeaf := [⟨⟨9369256310921856,[6, 2, 10, 1, 12, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2963452357791652,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42166175841836567,[6, 2, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17558709527377859,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t33501 : CornerProof.Search := .done
def c33508 : Cut := ⟨33508,[(72510936958291515,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-18357953355256130,-18187972305670425),(-9687242798473938,-9149062643003164),(-17763019681706163,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f33508 : AnnotatedLeaf := [⟨⟨9369256310921856,[6, 2, 10, 1, 12, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2963452357791652,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨42166175841836567,[6, 2, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17558709527377859,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t33508 : CornerProof.Search := .done
def c33520 : Cut := ⟨33520,[(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f33520 : AnnotatedLeaf := [⟨⟨29886330539777990,[4, 9, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15211201649158729,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11970301040367348,[6, 2, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨14989760808623867,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩]
def t33520 : CornerProof.Search := .done
def c33525 : Cut := ⟨33525,[(73100456770960552,75458536021636699),(345532300200639129,345753370130390018),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8341792409797002,-8072702332061615),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f33525 : AnnotatedLeaf := [⟨⟨39348753491275981,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10416383133776211,[2, 7, 10, 1, 12, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16240237413610892,[6, 2, 7, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6052219999264851,[6, 2, 7, 10, 1, 3, 12, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t33525 : CornerProof.Search := .done
def c33532 : Cut := ⟨33532,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-11839963420357035),(-4079545190056918,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f33532 : AnnotatedLeaf := [⟨⟨1559982132704081,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨22606884804584850,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32439307019573411,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15451420081065591,[0, 9, 6, 2, 1, 12]⟩,(.rotate 3 .terminal)⟩]
def t33532 : CornerProof.Search := .done
def c33535 : Cut := ⟨33535,[(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-4079545190056918,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f33535 : AnnotatedLeaf := [⟨⟨1492611593875351,[2, 7, 10, 1, 11, 3, 12, 4, 0, 6]⟩,(.rotate 9 .terminal)⟩,⟨⟨17010592036217910,[4, 0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7120867840732684,[2, 7, 1, 11, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨46433522567101989,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33535 : CornerProof.Search := .done
def c33537 : Cut := ⟨33537,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12918559768513574),(-11839963420357035,-11301783264886261),(-3399620991714099,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f33537 : AnnotatedLeaf := [⟨⟨18481009837575189,[6, 2, 7, 1, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨16538055285062370,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨5770289120208937,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31268239795081438,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t33537 : CornerProof.Search := .done
def c33548 : Cut := ⟨33548,[(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]⟩
def f33548 : AnnotatedLeaf := [⟨⟨17429490716230379,[2, 6, 10, 1, 11, 7, 8, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15741312578546243,[2, 6, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨606305638053340,[2, 6, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38280485105097972,[9, 6, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33548 : CornerProof.Search := .done
def c33549 : Cut := ⟨33549,[(4716158501352293,9432317002704587),(438602740625763297,442139859501777517),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-19207858603184654,-19037877553598949),(10763603109415485,12916323731298582),(-6799241983428197,-6119317785085377),(0,2152720621883097)]⟩
def f33549 : AnnotatedLeaf := [⟨⟨797668774973389,[8, 2, 6, 1, 11]⟩,.terminal⟩,⟨⟨15429736782646654,[8, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨586893322825828,[8, 9, 6, 1, 11, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨55243295157482063,[2, 6, 10, 1, 11, 7, 4, 8, 12, 0]⟩,(.cut 4 9 true (.side 7 true) (.cut 0 4 true (.side 7 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩]
def t33549 : CornerProof.Search := .done
def c33553 : Cut := ⟨33553,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-3778998549788258,0),(-10874468761874421,0),(0,4305441243766194)]⟩
def f33553 : AnnotatedLeaf := [⟨⟨9555829851017492,[4, 9, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23316957103047118,[4, 9, 6, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1487995441778705,[4, 5, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨37696811642084619,[4, 5, 0, 2, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t33553 : CornerProof.Search := .done
def c33555 : Cut := ⟨33555,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-13598483966856393,-12238635570170754),(0,2152720621883097),(-16318180760227671,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0)]⟩
def f33555 : AnnotatedLeaf := [⟨⟨10576837607889332,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6334333628483685,[9, 2, 1, 11, 8, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14732685845280907,[0, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40413736956274010,[4, 0, 6, 2, 1, 3]⟩,(.rotate 4 .terminal)⟩]
def t33555 : CornerProof.Search := .done
def c33563 : Cut := ⟨33563,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,0)]⟩
def f33563 : AnnotatedLeaf := [⟨⟨19076863181008527,[6, 2, 1, 11, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨35642490312188821,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10692030473677463,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6646210071053123,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33563 : CornerProof.Search := .done
def c33569 : Cut := ⟨33569,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-6727251943384680,-6458161865649292),(-8159090380113836,-7479166181771017),(-8072702332061615,-7803612254326228),(-2039772595028460,-1359848396685640),(-1614540466412324,0)]⟩
def f33569 : AnnotatedLeaf := [⟨⟨3627705920943066,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13183850303358534,[6, 2, 7, 1, 11, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨20682178959270439,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨34563858854355895,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t33569 : CornerProof.Search := .done
def c33571 : Cut := ⟨33571,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33571 : AnnotatedLeaf := [⟨⟨5988940827672814,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11882743797764569,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37934670373296899,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16251239039193652,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t33571 : CornerProof.Search := .done
def c33595 : Cut := ⟨33595,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-10225422953944712,-9687242798473938),(-12238635570170754,-11898673470999344),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f33595 : AnnotatedLeaf := [⟨⟨14909849600343912,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨15491128555730276,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28884322238612461,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12772293643241285,[2, 10, 1, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t33595 : CornerProof.Search := .done
def c33607 : Cut := ⟨33607,[(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-8610882487532389,-8072702332061615),(-6799241983428197,-6119317785085377),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f33607 : AnnotatedLeaf := [⟨⟨17669538736363749,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33302435219676992,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9378535392857438,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11707084689029755,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t33607 : CornerProof.Search := .done
def c33610 : Cut := ⟨33610,[(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-9518938776799475,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-5841709148654)]⟩
def f33610 : AnnotatedLeaf := [⟨⟨1229387870478391,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3204499061079358,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29362357289434064,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨38261349816936121,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t33610 : CornerProof.Search := .done
def cuts : List Cut := [c33499,c33501,c33508,c33520,c33525,c33532,c33535,c33537,c33548,c33549,c33553,c33555,c33563,c33569,c33571,c33595,c33607,c33610]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33499,t33499,c33499.box),(f33501,t33501,c33501.box),(f33508,t33508,c33508.box),(f33520,t33520,c33520.box),(f33525,t33525,c33525.box),(f33532,t33532,c33532.box),(f33535,t33535,c33535.box),(f33537,t33537,c33537.box),(f33548,t33548,c33548.box),(f33549,t33549,c33549.box),(f33553,t33553,c33553.box),(f33555,t33555,c33555.box),(f33563,t33563,c33563.box),(f33569,t33569,c33569.box),(f33571,t33571,c33571.box),(f33595,t33595,c33595.box),(f33607,t33607,c33607.box),(f33610,t33610,c33610.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33499 : FifthStrict.CornerKernel.rawCheck f33499 t33499 c33499.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33499 : StrictCut c33499 := physical c33499 f33499 t33499 check33499
theorem check33501 : FifthStrict.CornerKernel.rawCheck f33501 t33501 c33501.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33501 : StrictCut c33501 := physical c33501 f33501 t33501 check33501
theorem check33508 : FifthStrict.CornerKernel.rawCheck f33508 t33508 c33508.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33508 : StrictCut c33508 := physical c33508 f33508 t33508 check33508
theorem check33520 : FifthStrict.CornerKernel.rawCheck f33520 t33520 c33520.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33520 : StrictCut c33520 := physical c33520 f33520 t33520 check33520
theorem check33525 : FifthStrict.CornerKernel.rawCheck f33525 t33525 c33525.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33525 : StrictCut c33525 := physical c33525 f33525 t33525 check33525
theorem check33532 : FifthStrict.CornerKernel.rawCheck f33532 t33532 c33532.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33532 : StrictCut c33532 := physical c33532 f33532 t33532 check33532
theorem check33535 : FifthStrict.CornerKernel.rawCheck f33535 t33535 c33535.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33535 : StrictCut c33535 := physical c33535 f33535 t33535 check33535
theorem check33537 : FifthStrict.CornerKernel.rawCheck f33537 t33537 c33537.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33537 : StrictCut c33537 := physical c33537 f33537 t33537 check33537
theorem check33548 : FifthStrict.CornerKernel.rawCheck f33548 t33548 c33548.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33548 : StrictCut c33548 := physical c33548 f33548 t33548 check33548
theorem check33549 : FifthStrict.CornerKernel.rawCheck f33549 t33549 c33549.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33549 : StrictCut c33549 := physical c33549 f33549 t33549 check33549
theorem check33553 : FifthStrict.CornerKernel.rawCheck f33553 t33553 c33553.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33553 : StrictCut c33553 := physical c33553 f33553 t33553 check33553
theorem check33555 : FifthStrict.CornerKernel.rawCheck f33555 t33555 c33555.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33555 : StrictCut c33555 := physical c33555 f33555 t33555 check33555
theorem check33563 : FifthStrict.CornerKernel.rawCheck f33563 t33563 c33563.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33563 : StrictCut c33563 := physical c33563 f33563 t33563 check33563
theorem check33569 : FifthStrict.CornerKernel.rawCheck f33569 t33569 c33569.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33569 : StrictCut c33569 := physical c33569 f33569 t33569 check33569
theorem check33571 : FifthStrict.CornerKernel.rawCheck f33571 t33571 c33571.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33571 : StrictCut c33571 := physical c33571 f33571 t33571 check33571
theorem check33595 : FifthStrict.CornerKernel.rawCheck f33595 t33595 c33595.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33595 : StrictCut c33595 := physical c33595 f33595 t33595 check33595
theorem check33607 : FifthStrict.CornerKernel.rawCheck f33607 t33607 c33607.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33607 : StrictCut c33607 := physical c33607 f33607 t33607 check33607
theorem check33610 : FifthStrict.CornerKernel.rawCheck f33610 t33610 c33610.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33610 : StrictCut c33610 := physical c33610 f33610 t33610 check33610
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33499
  · exact area33501
  · exact area33508
  · exact area33520
  · exact area33525
  · exact area33532
  · exact area33535
  · exact area33537
  · exact area33548
  · exact area33549
  · exact area33553
  · exact area33555
  · exact area33563
  · exact area33569
  · exact area33571
  · exact area33595
  · exact area33607
  · exact area33610
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0583
