import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0417
def c4211 : Cut := ⟨4211,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4211 : AnnotatedLeaf := [⟨⟨11003435065782900,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨24466331932875418,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3731212331322907,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32856614707946709,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4211 : CornerProof.Search := .done
def c4224 : Cut := ⟨4224,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4224 : AnnotatedLeaf := [⟨⟨19225244106742215,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42447485128528421,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨2383273724249521,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8001591078407777,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4224 : CornerProof.Search := .done
def c4226 : Cut := ⟨4226,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4226 : AnnotatedLeaf := [⟨⟨48808490544767384,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5942202182509586,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14131573037135604,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3175328273515360,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t4226 : CornerProof.Search := .done
def c4228 : Cut := ⟨4228,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4228 : AnnotatedLeaf := [⟨⟨1281196056893759,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18282122825862099,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13944945611904573,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨38549329543267504,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t4228 : CornerProof.Search := .done
def c4238 : Cut := ⟨4238,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f4238 : AnnotatedLeaf := [⟨⟨13863432304338234,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2966881503667441,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2289915756625604,[0, 6, 2, 7, 1, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨52937364473296654,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t4238 : CornerProof.Search := .done
def c4248 : Cut := ⟨4248,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4248 : AnnotatedLeaf := [⟨⟨4213608091562903,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨43168259905419760,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21872378235173710,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2803347805771562,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4248 : CornerProof.Search := .done
def c4249 : Cut := ⟨4249,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f4249 : AnnotatedLeaf := [⟨⟨4213608091562903,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨43168259905419760,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨21872378235173710,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2803347805771562,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t4249 : CornerProof.Search := .done
def c4256 : Cut := ⟨4256,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f4256 : AnnotatedLeaf := [⟨⟨4213608091562903,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨43168259905419760,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21872378235173710,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2803347805771562,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4256 : CornerProof.Search := .done
def c4258 : Cut := ⟨4258,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4258 : AnnotatedLeaf := [⟨⟨3439611821498041,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1901845695114181,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨21550217667371795,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨45165918853943917,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4258 : CornerProof.Search := .done
def c4273 : Cut := ⟨4273,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f4273 : AnnotatedLeaf := [⟨⟨4484069713543208,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27274716060067074,[6, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨1547957952484584,[0, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨38750850311833068,[0, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t4273 : CornerProof.Search := .done
def c4288 : Cut := ⟨4288,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8839014578456656,-8159090380113836),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f4288 : AnnotatedLeaf := [⟨⟨12034784828816224,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨31596624873568163,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14982892741078389,[6, 2, 10, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13443291594465158,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩]
def t4288 : CornerProof.Search := .done
def c4334 : Cut := ⟨4334,[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f4334 : AnnotatedLeaf := [⟨⟨20056323663002739,[9, 0, 2, 10, 1, 7, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1817800311501727,[9, 2, 10, 1, 7, 8, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4734533551738137,[9, 0, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨45448936511685331,[9, 2, 6, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4334 : CornerProof.Search := .done
def c4343 : Cut := ⟨4343,[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f4343 : AnnotatedLeaf := [⟨⟨20056323663002739,[9, 0, 2, 10, 1, 7, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1817800311501727,[9, 2, 10, 1, 7, 8, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4734533551738137,[9, 0, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨45448936511685331,[9, 2, 6, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4343 : CornerProof.Search := .done
def c4369 : Cut := ⟨4369,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-307404901925204)]⟩
def f4369 : AnnotatedLeaf := [⟨⟨18990824756316540,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17599944791396384,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16127451746868912,[0, 9, 6, 2, 7, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19339372743346098,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4369 : CornerProof.Search := .done
def c4372 : Cut := ⟨4372,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9260411081342151),(-5439393586742557,-4079545190056918),(-2152720621883098,-633038933990123)]⟩
def f4372 : AnnotatedLeaf := [⟨⟨262940394166873,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨10651830961771722,[0, 9, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨15647514415847336,[0, 9, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨45495308266142003,[6, 2, 7, 1, 8, 5, 4, 0, 9]⟩,.terminal⟩]
def t4372 : CornerProof.Search := .done
def c4374 : Cut := ⟨4374,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9114889329030675),(-2719696793371279,-1359848396685640),(-3799547934455995,-2152720621883098)]⟩
def f4374 : AnnotatedLeaf := [⟨⟨5427431599214127,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25207009661355280,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨35956942447125387,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5466210330233140,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4374 : CornerProof.Search := .done
def c4378 : Cut := ⟨4378,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f4378 : AnnotatedLeaf := [⟨⟨5183965340606384,[6, 2, 7, 1, 12, 0, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6000626623870726,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨58023936102162800,[6, 2, 7, 1, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2849065971288024,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t4378 : CornerProof.Search := .done
def c4385 : Cut := ⟨4385,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4385 : AnnotatedLeaf := [⟨⟨18990824756316540,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17599944791396384,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16127451746868912,[0, 9, 6, 2, 7, 1, 8, 5, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19339372743346098,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4385 : CornerProof.Search := .done
def cuts : List Cut := [c4211,c4224,c4226,c4228,c4238,c4248,c4249,c4256,c4258,c4273,c4288,c4334,c4343,c4369,c4372,c4374,c4378,c4385]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4211,t4211,c4211.box),(f4224,t4224,c4224.box),(f4226,t4226,c4226.box),(f4228,t4228,c4228.box),(f4238,t4238,c4238.box),(f4248,t4248,c4248.box),(f4249,t4249,c4249.box),(f4256,t4256,c4256.box),(f4258,t4258,c4258.box),(f4273,t4273,c4273.box),(f4288,t4288,c4288.box),(f4334,t4334,c4334.box),(f4343,t4343,c4343.box),(f4369,t4369,c4369.box),(f4372,t4372,c4372.box),(f4374,t4374,c4374.box),(f4378,t4378,c4378.box),(f4385,t4385,c4385.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4211 : FifthStrict.CornerKernel.rawCheck f4211 t4211 c4211.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4211 : StrictCut c4211 := physical c4211 f4211 t4211 check4211
theorem check4224 : FifthStrict.CornerKernel.rawCheck f4224 t4224 c4224.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4224 : StrictCut c4224 := physical c4224 f4224 t4224 check4224
theorem check4226 : FifthStrict.CornerKernel.rawCheck f4226 t4226 c4226.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4226 : StrictCut c4226 := physical c4226 f4226 t4226 check4226
theorem check4228 : FifthStrict.CornerKernel.rawCheck f4228 t4228 c4228.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4228 : StrictCut c4228 := physical c4228 f4228 t4228 check4228
theorem check4238 : FifthStrict.CornerKernel.rawCheck f4238 t4238 c4238.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4238 : StrictCut c4238 := physical c4238 f4238 t4238 check4238
theorem check4248 : FifthStrict.CornerKernel.rawCheck f4248 t4248 c4248.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4248 : StrictCut c4248 := physical c4248 f4248 t4248 check4248
theorem check4249 : FifthStrict.CornerKernel.rawCheck f4249 t4249 c4249.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4249 : StrictCut c4249 := physical c4249 f4249 t4249 check4249
theorem check4256 : FifthStrict.CornerKernel.rawCheck f4256 t4256 c4256.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4256 : StrictCut c4256 := physical c4256 f4256 t4256 check4256
theorem check4258 : FifthStrict.CornerKernel.rawCheck f4258 t4258 c4258.box = true := check_of_batch batchCheckOK 8 rfl
theorem area4258 : StrictCut c4258 := physical c4258 f4258 t4258 check4258
theorem check4273 : FifthStrict.CornerKernel.rawCheck f4273 t4273 c4273.box = true := check_of_batch batchCheckOK 9 rfl
theorem area4273 : StrictCut c4273 := physical c4273 f4273 t4273 check4273
theorem check4288 : FifthStrict.CornerKernel.rawCheck f4288 t4288 c4288.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4288 : StrictCut c4288 := physical c4288 f4288 t4288 check4288
theorem check4334 : FifthStrict.CornerKernel.rawCheck f4334 t4334 c4334.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4334 : StrictCut c4334 := physical c4334 f4334 t4334 check4334
theorem check4343 : FifthStrict.CornerKernel.rawCheck f4343 t4343 c4343.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4343 : StrictCut c4343 := physical c4343 f4343 t4343 check4343
theorem check4369 : FifthStrict.CornerKernel.rawCheck f4369 t4369 c4369.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4369 : StrictCut c4369 := physical c4369 f4369 t4369 check4369
theorem check4372 : FifthStrict.CornerKernel.rawCheck f4372 t4372 c4372.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4372 : StrictCut c4372 := physical c4372 f4372 t4372 check4372
theorem check4374 : FifthStrict.CornerKernel.rawCheck f4374 t4374 c4374.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4374 : StrictCut c4374 := physical c4374 f4374 t4374 check4374
theorem check4378 : FifthStrict.CornerKernel.rawCheck f4378 t4378 c4378.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4378 : StrictCut c4378 := physical c4378 f4378 t4378 check4378
theorem check4385 : FifthStrict.CornerKernel.rawCheck f4385 t4385 c4385.box = true := check_of_batch batchCheckOK 17 rfl
theorem area4385 : StrictCut c4385 := physical c4385 f4385 t4385 check4385
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4211
  · exact area4224
  · exact area4226
  · exact area4228
  · exact area4238
  · exact area4248
  · exact area4249
  · exact area4256
  · exact area4258
  · exact area4273
  · exact area4288
  · exact area4334
  · exact area4343
  · exact area4369
  · exact area4372
  · exact area4374
  · exact area4378
  · exact area4385
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0417
