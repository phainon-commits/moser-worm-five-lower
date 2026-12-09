import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0464
def c10891 : Cut := ⟨10891,[(70742377520284405,71331897332953441),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12578597669342164),(-9418152720738551,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f10891 : AnnotatedLeaf := [⟨⟨10481897260173531,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19781523669458192,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8499314561761959,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33294858546534251,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t10891 : CornerProof.Search := .done
def c10897 : Cut := ⟨10897,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12578597669342164),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9073398566383636),(-4079545190056918,-2719696793371279),(-2152720621883098,-426505296230793)]⟩
def f10897 : AnnotatedLeaf := [⟨⟨10481897260173531,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19781523669458192,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8499314561761959,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨33294858546534251,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t10897 : CornerProof.Search := .done
def c10898 : Cut := ⟨10898,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12578597669342164),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8998208628732879),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f10898 : AnnotatedLeaf := [⟨⟨10481897260173531,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19781523669458192,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8499314561761959,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33294858546534251,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t10898 : CornerProof.Search := .done
def c10899 : Cut := ⟨10899,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12578597669342164),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8998208628732879),(-2719696793371279,-1359848396685640),(-2152720621883098,-387713090480475)]⟩
def f10899 : AnnotatedLeaf := [⟨⟨10481897260173531,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19781523669458192,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨8499314561761959,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨33294858546534251,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t10899 : CornerProof.Search := .done
def c10942 : Cut := ⟨10942,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-7534522176590841,-6996342021120067),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f10942 : AnnotatedLeaf := [⟨⟨23822621053035495,[4, 0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨24394729094313464,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2091467127322433,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21748776763256541,[2, 10, 1, 8, 4, 0, 6]⟩,(.rotate 5 .terminal)⟩]
def t10942 : CornerProof.Search := .done
def c10944 : Cut := ⟨10944,[(71331897332953441,71921417145622478),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12578597669342164),(-9418152720738551,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f10944 : AnnotatedLeaf := [⟨⟨10481897260173531,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19781523669458192,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8499314561761959,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33294858546534251,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t10944 : CornerProof.Search := .done
def c10975 : Cut := ⟨10975,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f10975 : AnnotatedLeaf := [⟨⟨685435828982149,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨675895907944225,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨4392145980552065,[0, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨66304116320449495,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t10975 : CornerProof.Search := .done
def c11004 : Cut := ⟨11004,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-111348438338988)]⟩
def f11004 : AnnotatedLeaf := [⟨⟨9537656853743533,[12, 0, 6, 2, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨21576390210505469,[0, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨10527905961909154,[0, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30415641011769778,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t11004 : CornerProof.Search := .done
def c11012 : Cut := ⟨11012,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-10198862975142295,-10028881925556590),(-7534522176590841,-6996342021120067),(-11388730322242229,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f11012 : AnnotatedLeaf := [⟨⟨9537656853743533,[12, 0, 6, 2, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨21576390210505469,[0, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨10527905961909154,[0, 6, 2, 10, 1, 8, 5, 4, 12]⟩,.terminal⟩,⟨⟨30415641011769778,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,.terminal⟩]
def t11012 : CornerProof.Search := .done
def c11026 : Cut := ⟨11026,[(70742377520284405,75458536021636699),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5381801554707744),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f11026 : AnnotatedLeaf := [⟨⟨25187986816798214,[2, 7, 1, 11, 3, 5, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8754334250094271,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20142045198452154,[2, 7, 1, 5, 12, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17973227772583295,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t11026 : CornerProof.Search := .done
def c11048 : Cut := ⟨11048,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f11048 : AnnotatedLeaf := [⟨⟨27746183233053491,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10235632516449201,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20160788387486479,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13914989900938764,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t11048 : CornerProof.Search := .done
def c11049 : Cut := ⟨11049,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11049 : AnnotatedLeaf := [⟨⟨27746183233053491,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10235632516449201,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20160788387486479,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13914989900938764,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t11049 : CornerProof.Search := .done
def c11050 : Cut := ⟨11050,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11050 : AnnotatedLeaf := [⟨⟨27746183233053491,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10235632516449201,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20160788387486479,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13914989900938764,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t11050 : CornerProof.Search := .done
def c11051 : Cut := ⟨11051,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f11051 : AnnotatedLeaf := [⟨⟨27746183233053491,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10235632516449201,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20160788387486479,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13914989900938764,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t11051 : CornerProof.Search := .done
def c11088 : Cut := ⟨11088,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11088 : AnnotatedLeaf := [⟨⟨767916987028663,[8, 5, 2, 10, 1, 7, 4]⟩,.terminal⟩,⟨⟨29543006686493466,[0, 5, 2, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36708978408874307,[0, 5, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨5037691955531498,[5, 1, 11, 4, 9]⟩,.terminal⟩]
def t11088 : CornerProof.Search := .done
def c11090 : Cut := ⟨11090,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11090 : AnnotatedLeaf := [⟨⟨21853452956617994,[5, 6, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28823745869262973,[0, 5, 10, 1, 7, 4]⟩,.terminal⟩,⟨⟨3557712849031918,[5, 1, 11, 7, 4, 9]⟩,.terminal⟩,⟨⟨17822682363015049,[5, 6, 1, 7, 12, 9]⟩,(.rotate 5 .terminal)⟩]
def t11090 : CornerProof.Search := .done
def c11102 : Cut := ⟨11102,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11102 : AnnotatedLeaf := [⟨⟨5143887189888977,[0, 8, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2474853012690890,[0, 8, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8328337879567495,[0, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨56110515955780572,[0, 9, 8, 2, 5, 1, 6, 4]⟩,(.cut 4 7 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩]
def t11102 : CornerProof.Search := .done
def c11103 : Cut := ⟨11103,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-16177264208751158,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11103 : AnnotatedLeaf := [⟨⟨14955172674072264,[8, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨40358145459222471,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10415940350277231,[8, 5, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6328335554355968,[0, 8, 5, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t11103 : CornerProof.Search := .done
def cuts : List Cut := [c10891,c10897,c10898,c10899,c10942,c10944,c10975,c11004,c11012,c11026,c11048,c11049,c11050,c11051,c11088,c11090,c11102,c11103]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10891,t10891,c10891.box),(f10897,t10897,c10897.box),(f10898,t10898,c10898.box),(f10899,t10899,c10899.box),(f10942,t10942,c10942.box),(f10944,t10944,c10944.box),(f10975,t10975,c10975.box),(f11004,t11004,c11004.box),(f11012,t11012,c11012.box),(f11026,t11026,c11026.box),(f11048,t11048,c11048.box),(f11049,t11049,c11049.box),(f11050,t11050,c11050.box),(f11051,t11051,c11051.box),(f11088,t11088,c11088.box),(f11090,t11090,c11090.box),(f11102,t11102,c11102.box),(f11103,t11103,c11103.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10891 : FifthStrict.CornerKernel.rawCheck f10891 t10891 c10891.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10891 : StrictCut c10891 := physical c10891 f10891 t10891 check10891
theorem check10897 : FifthStrict.CornerKernel.rawCheck f10897 t10897 c10897.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10897 : StrictCut c10897 := physical c10897 f10897 t10897 check10897
theorem check10898 : FifthStrict.CornerKernel.rawCheck f10898 t10898 c10898.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10898 : StrictCut c10898 := physical c10898 f10898 t10898 check10898
theorem check10899 : FifthStrict.CornerKernel.rawCheck f10899 t10899 c10899.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10899 : StrictCut c10899 := physical c10899 f10899 t10899 check10899
theorem check10942 : FifthStrict.CornerKernel.rawCheck f10942 t10942 c10942.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10942 : StrictCut c10942 := physical c10942 f10942 t10942 check10942
theorem check10944 : FifthStrict.CornerKernel.rawCheck f10944 t10944 c10944.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10944 : StrictCut c10944 := physical c10944 f10944 t10944 check10944
theorem check10975 : FifthStrict.CornerKernel.rawCheck f10975 t10975 c10975.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10975 : StrictCut c10975 := physical c10975 f10975 t10975 check10975
theorem check11004 : FifthStrict.CornerKernel.rawCheck f11004 t11004 c11004.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11004 : StrictCut c11004 := physical c11004 f11004 t11004 check11004
theorem check11012 : FifthStrict.CornerKernel.rawCheck f11012 t11012 c11012.box = true := check_of_batch batchCheckOK 8 rfl
theorem area11012 : StrictCut c11012 := physical c11012 f11012 t11012 check11012
theorem check11026 : FifthStrict.CornerKernel.rawCheck f11026 t11026 c11026.box = true := check_of_batch batchCheckOK 9 rfl
theorem area11026 : StrictCut c11026 := physical c11026 f11026 t11026 check11026
theorem check11048 : FifthStrict.CornerKernel.rawCheck f11048 t11048 c11048.box = true := check_of_batch batchCheckOK 10 rfl
theorem area11048 : StrictCut c11048 := physical c11048 f11048 t11048 check11048
theorem check11049 : FifthStrict.CornerKernel.rawCheck f11049 t11049 c11049.box = true := check_of_batch batchCheckOK 11 rfl
theorem area11049 : StrictCut c11049 := physical c11049 f11049 t11049 check11049
theorem check11050 : FifthStrict.CornerKernel.rawCheck f11050 t11050 c11050.box = true := check_of_batch batchCheckOK 12 rfl
theorem area11050 : StrictCut c11050 := physical c11050 f11050 t11050 check11050
theorem check11051 : FifthStrict.CornerKernel.rawCheck f11051 t11051 c11051.box = true := check_of_batch batchCheckOK 13 rfl
theorem area11051 : StrictCut c11051 := physical c11051 f11051 t11051 check11051
theorem check11088 : FifthStrict.CornerKernel.rawCheck f11088 t11088 c11088.box = true := check_of_batch batchCheckOK 14 rfl
theorem area11088 : StrictCut c11088 := physical c11088 f11088 t11088 check11088
theorem check11090 : FifthStrict.CornerKernel.rawCheck f11090 t11090 c11090.box = true := check_of_batch batchCheckOK 15 rfl
theorem area11090 : StrictCut c11090 := physical c11090 f11090 t11090 check11090
theorem check11102 : FifthStrict.CornerKernel.rawCheck f11102 t11102 c11102.box = true := check_of_batch batchCheckOK 16 rfl
theorem area11102 : StrictCut c11102 := physical c11102 f11102 t11102 check11102
theorem check11103 : FifthStrict.CornerKernel.rawCheck f11103 t11103 c11103.box = true := check_of_batch batchCheckOK 17 rfl
theorem area11103 : StrictCut c11103 := physical c11103 f11103 t11103 check11103
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10891
  · exact area10897
  · exact area10898
  · exact area10899
  · exact area10942
  · exact area10944
  · exact area10975
  · exact area11004
  · exact area11012
  · exact area11026
  · exact area11048
  · exact area11049
  · exact area11050
  · exact area11051
  · exact area11088
  · exact area11090
  · exact area11102
  · exact area11103
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0464
