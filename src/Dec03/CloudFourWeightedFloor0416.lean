import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0416
def c4096 : Cut := ⟨4096,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f4096 : AnnotatedLeaf := [⟨⟨10958087121226518,[9, 6, 2, 7, 10, 1, 3, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨5168295691038600,[9, 6, 2, 7, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3415222123940832,[4, 0, 9, 6, 2, 7, 1, 3]⟩,(.rotate 3 .terminal)⟩,⟨⟨52515989101721984,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩]
def t4096 : CornerProof.Search := .done
def c4099 : Cut := ⟨4099,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4099 : AnnotatedLeaf := [⟨⟨10933704128465158,[4, 0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37026433794931894,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8340459984485185,[4, 0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15756996130045696,[4, 0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4099 : CornerProof.Search := .done
def c4105 : Cut := ⟨4105,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f4105 : AnnotatedLeaf := [⟨⟨10958087121226518,[9, 6, 2, 7, 10, 1, 3, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨5168295691038600,[9, 6, 2, 7, 10, 1, 8, 4, 0]⟩,(.rotate 8 .terminal)⟩,⟨⟨3415222123940832,[4, 0, 9, 6, 2, 7, 1, 3]⟩,(.rotate 1 .terminal)⟩,⟨⟨52515989101721984,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t4105 : CornerProof.Search := .done
def c4121 : Cut := ⟨4121,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4121 : AnnotatedLeaf := [⟨⟨408039601009852,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨38176025483087088,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4835444303465544,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28638084650365451,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4121 : CornerProof.Search := .done
def c4133 : Cut := ⟨4133,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4133 : AnnotatedLeaf := [⟨⟨408039601009852,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨38176025483087088,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4835444303465544,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28638084650365451,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4133 : CornerProof.Search := .done
def c4135 : Cut := ⟨4135,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4135 : AnnotatedLeaf := [⟨⟨408039601009852,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨38176025483087088,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4835444303465544,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28638084650365451,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4135 : CornerProof.Search := .done
def c4157 : Cut := ⟨4157,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4157 : AnnotatedLeaf := [⟨⟨22156960191224093,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨9438232145777970,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17310465423367268,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨23151936277558603,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4157 : CornerProof.Search := .done
def c4168 : Cut := ⟨4168,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f4168 : AnnotatedLeaf := [⟨⟨12295175092958251,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16314974269350576,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩,⟨⟨10695640260216356,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩,⟨⟨32751804415402751,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4168 : CornerProof.Search := .done
def c4169 : Cut := ⟨4169,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f4169 : AnnotatedLeaf := [⟨⟨25387804949835599,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6247642073845376,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14023003355795499,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨26399143658451459,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4169 : CornerProof.Search := .done
def c4180 : Cut := ⟨4180,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f4180 : AnnotatedLeaf := [⟨⟨9198340679036221,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨47274292973887357,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13159232920378620,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨2425727464625737,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4180 : CornerProof.Search := .done
def c4187 : Cut := ⟨4187,[(70742377520284405,73100456770960552),(344426950551884685,344648020481635574),(5305678314021330,7074237752028440),(-12238635570170754,-11898673470999344),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f4187 : AnnotatedLeaf := [⟨⟨9599086240891243,[6, 2, 7, 1, 11, 5, 4, 0, 9]⟩,.terminal⟩,⟨⟨2527283057336462,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨44135362457055736,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨15795862282644494,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t4187 : CornerProof.Search := .done
def c4188 : Cut := ⟨4188,[(70742377520284405,73100456770960552),(344426950551884685,344648020481635574),(5305678314021330,7074237752028440),(-11898673470999344,-11558711371827934),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f4188 : AnnotatedLeaf := [⟨⟨18671278419035496,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨10531590050519532,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨681121669454940,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨42173603898917967,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t4188 : CornerProof.Search := .done
def c4189 : Cut := ⟨4189,[(70742377520284405,73100456770960552),(344648020481635574,344869090411386463),(3537118876014220,5305678314021330),(-12238635570170754,-11898673470999344),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f4189 : AnnotatedLeaf := [⟨⟨9599086240891243,[6, 2, 7, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2527283057336462,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨44135362457055736,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15795862282644494,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4189 : CornerProof.Search := .done
def c4190 : Cut := ⟨4190,[(70742377520284405,73100456770960552),(344648020481635574,344869090411386463),(3537118876014220,5305678314021330),(-11898673470999344,-11558711371827934),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f4190 : AnnotatedLeaf := [⟨⟨19315218677512460,[6, 2, 10, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8684940553180937,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨16491118425949063,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27566316381285474,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t4190 : CornerProof.Search := .done
def c4191 : Cut := ⟨4191,[(70742377520284405,73100456770960552),(344648020481635574,344869090411386463),(5305678314021330,7074237752028440),(-12238635570170754,-11898673470999344),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f4191 : AnnotatedLeaf := [⟨⟨9599086240891243,[6, 2, 7, 1, 11, 5, 4, 0, 9]⟩,.terminal⟩,⟨⟨2527283057336462,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨44135362457055736,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨15795862282644494,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t4191 : CornerProof.Search := .done
def c4192 : Cut := ⟨4192,[(70742377520284405,73100456770960552),(344648020481635574,344869090411386463),(5305678314021330,7074237752028440),(-11898673470999344,-11558711371827934),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f4192 : AnnotatedLeaf := [⟨⟨9986613350721506,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨2814835803873841,[6, 2, 7, 10, 1, 3, 4, 0, 9]⟩,.terminal⟩,⟨⟨16686112672050446,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨42570032211282141,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t4192 : CornerProof.Search := .done
def c4193 : Cut := ⟨4193,[(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,16658142859399078),(-6458161865649292,-6189071787913905),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f4193 : AnnotatedLeaf := [⟨⟨889908403174740,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1131394009026245,[0, 7, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25246525851356956,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨44789765774369993,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t4193 : CornerProof.Search := .done
def c4205 : Cut := ⟨4205,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4205 : AnnotatedLeaf := [⟨⟨4364272454609950,[6, 2, 10, 1, 11, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6880300262388904,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13161162983036856,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨47651858337892224,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t4205 : CornerProof.Search := .done
def cuts : List Cut := [c4096,c4099,c4105,c4121,c4133,c4135,c4157,c4168,c4169,c4180,c4187,c4188,c4189,c4190,c4191,c4192,c4193,c4205]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4096,t4096,c4096.box),(f4099,t4099,c4099.box),(f4105,t4105,c4105.box),(f4121,t4121,c4121.box),(f4133,t4133,c4133.box),(f4135,t4135,c4135.box),(f4157,t4157,c4157.box),(f4168,t4168,c4168.box),(f4169,t4169,c4169.box),(f4180,t4180,c4180.box),(f4187,t4187,c4187.box),(f4188,t4188,c4188.box),(f4189,t4189,c4189.box),(f4190,t4190,c4190.box),(f4191,t4191,c4191.box),(f4192,t4192,c4192.box),(f4193,t4193,c4193.box),(f4205,t4205,c4205.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4096 : FifthStrict.CornerKernel.rawCheck f4096 t4096 c4096.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4096 : StrictCut c4096 := physical c4096 f4096 t4096 check4096
theorem check4099 : FifthStrict.CornerKernel.rawCheck f4099 t4099 c4099.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4099 : StrictCut c4099 := physical c4099 f4099 t4099 check4099
theorem check4105 : FifthStrict.CornerKernel.rawCheck f4105 t4105 c4105.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4105 : StrictCut c4105 := physical c4105 f4105 t4105 check4105
theorem check4121 : FifthStrict.CornerKernel.rawCheck f4121 t4121 c4121.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4121 : StrictCut c4121 := physical c4121 f4121 t4121 check4121
theorem check4133 : FifthStrict.CornerKernel.rawCheck f4133 t4133 c4133.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4133 : StrictCut c4133 := physical c4133 f4133 t4133 check4133
theorem check4135 : FifthStrict.CornerKernel.rawCheck f4135 t4135 c4135.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4135 : StrictCut c4135 := physical c4135 f4135 t4135 check4135
theorem check4157 : FifthStrict.CornerKernel.rawCheck f4157 t4157 c4157.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4157 : StrictCut c4157 := physical c4157 f4157 t4157 check4157
theorem check4168 : FifthStrict.CornerKernel.rawCheck f4168 t4168 c4168.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4168 : StrictCut c4168 := physical c4168 f4168 t4168 check4168
theorem check4169 : FifthStrict.CornerKernel.rawCheck f4169 t4169 c4169.box = true := check_of_batch batchCheckOK 8 rfl
theorem area4169 : StrictCut c4169 := physical c4169 f4169 t4169 check4169
theorem check4180 : FifthStrict.CornerKernel.rawCheck f4180 t4180 c4180.box = true := check_of_batch batchCheckOK 9 rfl
theorem area4180 : StrictCut c4180 := physical c4180 f4180 t4180 check4180
theorem check4187 : FifthStrict.CornerKernel.rawCheck f4187 t4187 c4187.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4187 : StrictCut c4187 := physical c4187 f4187 t4187 check4187
theorem check4188 : FifthStrict.CornerKernel.rawCheck f4188 t4188 c4188.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4188 : StrictCut c4188 := physical c4188 f4188 t4188 check4188
theorem check4189 : FifthStrict.CornerKernel.rawCheck f4189 t4189 c4189.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4189 : StrictCut c4189 := physical c4189 f4189 t4189 check4189
theorem check4190 : FifthStrict.CornerKernel.rawCheck f4190 t4190 c4190.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4190 : StrictCut c4190 := physical c4190 f4190 t4190 check4190
theorem check4191 : FifthStrict.CornerKernel.rawCheck f4191 t4191 c4191.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4191 : StrictCut c4191 := physical c4191 f4191 t4191 check4191
theorem check4192 : FifthStrict.CornerKernel.rawCheck f4192 t4192 c4192.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4192 : StrictCut c4192 := physical c4192 f4192 t4192 check4192
theorem check4193 : FifthStrict.CornerKernel.rawCheck f4193 t4193 c4193.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4193 : StrictCut c4193 := physical c4193 f4193 t4193 check4193
theorem check4205 : FifthStrict.CornerKernel.rawCheck f4205 t4205 c4205.box = true := check_of_batch batchCheckOK 17 rfl
theorem area4205 : StrictCut c4205 := physical c4205 f4205 t4205 check4205
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4096
  · exact area4099
  · exact area4105
  · exact area4121
  · exact area4133
  · exact area4135
  · exact area4157
  · exact area4168
  · exact area4169
  · exact area4180
  · exact area4187
  · exact area4188
  · exact area4189
  · exact area4190
  · exact area4191
  · exact area4192
  · exact area4193
  · exact area4205
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0416
