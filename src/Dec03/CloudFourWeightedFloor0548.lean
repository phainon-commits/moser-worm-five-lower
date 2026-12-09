import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0548
def c29852 : Cut := ⟨29852,[(64847179393594037,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(5099431487571146,5439393586742556),(-6458161865649292,-5919981710178518),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f29852 : AnnotatedLeaf := [⟨⟨11067592841671262,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26972333284215937,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18593247106336636,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15424420805704100,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29852 : CornerProof.Search := .done
def c29873 : Cut := ⟨29873,[(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-9042943424263506),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f29873 : AnnotatedLeaf := [⟨⟨7964673667102220,[0, 5, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9330106925007999,[6, 10, 1, 8, 4, 12, 0, 5]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12853466391663289,[2, 10, 1, 8, 4, 12, 0, 5]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨41909347054154426,[9, 6, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29873 : CornerProof.Search := .done
def c29889 : Cut := ⟨29889,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4549479418070386,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f29889 : AnnotatedLeaf := [⟨⟨10711587830756048,[11, 0, 2, 7, 1, 10]⟩,(.rotate 5 .terminal)⟩,⟨⟨13390093476956298,[11, 0, 2, 7, 1, 8, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12836451563244835,[11, 0, 2, 1, 5]⟩,.terminal⟩,⟨⟨35119461166970753,[2, 1, 10, 11, 0, 6]⟩,(.rotate 1 .terminal)⟩]
def t29889 : CornerProof.Search := .done
def c29903 : Cut := ⟨29903,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]⟩
def f29903 : AnnotatedLeaf := [⟨⟨28278959113282831,[9, 6, 2, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4457203688124513,[9, 6, 2, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3148537908570405,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36172893327950185,[9, 6, 2, 7, 1, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t29903 : CornerProof.Search := .done
def c29904 : Cut := ⟨29904,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]⟩
def f29904 : AnnotatedLeaf := [⟨⟨28278959113282831,[9, 6, 2, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4457203688124513,[9, 6, 2, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3148537908570405,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36172893327950185,[9, 6, 2, 7, 1, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t29904 : CornerProof.Search := .done
def c29923 : Cut := ⟨29923,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9687242798473938,-9149062643003164),(-12238635570170754,-11558711371827934),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f29923 : AnnotatedLeaf := [⟨⟨6037912681790464,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1517806965468888,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16372332258319954,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨48129542132348627,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t29923 : CornerProof.Search := .done
def c29930 : Cut := ⟨29930,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,10611356628042660),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9380649265057599),(-5439393586742557,-2719696793371279),(-4305441243766195,-934119340886619)]⟩
def f29930 : AnnotatedLeaf := [⟨⟨3862517628596376,[4, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20663498264852387,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37244120653424563,[4, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10287457491054608,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t29930 : CornerProof.Search := .done
def c29936 : Cut := ⟨29936,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12918559768513574,-12578597669342164),(-10763603109415486,-10225422953944712),(-2719696793371279,-679924198342820),(-3229080932824647,-1326707127603760)]⟩
def f29936 : AnnotatedLeaf := [⟨⟨29314742237069296,[6, 2, 10, 1, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17529914825927059,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19633823491597585,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5579113483333994,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t29936 : CornerProof.Search := .done
def c29954 : Cut := ⟨29954,[(74279496396298625,74869016208967662),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-18017991256084720,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f29954 : AnnotatedLeaf := [⟨⟨3862517628596376,[4, 9, 6, 2, 10, 1, 8]⟩,(.rotate 6 .terminal)⟩,⟨⟨20663498264852387,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37244120653424563,[4, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10287457491054608,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩]
def t29954 : CornerProof.Search := .done
def c29961 : Cut := ⟨29961,[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f29961 : AnnotatedLeaf := [⟨⟨24230882447319796,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨7729528472801546,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17067898232787768,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23029284885018824,[6, 2, 10, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t29961 : CornerProof.Search := .done
def c29965 : Cut := ⟨29965,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f29965 : AnnotatedLeaf := [⟨⟨33478477542580027,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨12480181825209308,[4, 9, 6, 2, 7, 1, 11, 3]⟩,(.rotate 4 .terminal)⟩,⟨⟨10237937999172750,[2, 7, 10, 1, 11, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨15860996670965849,[4, 0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t29965 : CornerProof.Search := .done
def c29968 : Cut := ⟨29968,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3094086074426170)]⟩
def f29968 : AnnotatedLeaf := [⟨⟨54372948228470891,[4, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4720227957593787,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨9228583025882816,[4, 0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3735834825980440,[4, 0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t29968 : CornerProof.Search := .done
def c29971 : Cut := ⟨29971,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,0),(-3229080932824647,-1076360310941549)]⟩
def f29971 : AnnotatedLeaf := [⟨⟨4745299244517780,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨9185176540040685,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27935346855620637,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30191771397748833,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29971 : CornerProof.Search := .done
def c29972 : Cut := ⟨29972,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12578597669342164,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,0),(-3229080932824647,-1076360310941549)]⟩
def f29972 : AnnotatedLeaf := [⟨⟨22971119418650657,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨7438393382976571,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨12865914472295063,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28782166764005643,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t29972 : CornerProof.Search := .done
def c29973 : Cut := ⟨29973,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f29973 : AnnotatedLeaf := [⟨⟨16991455501807067,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨10645606349220181,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨32591470287888056,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11829061899012629,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t29973 : CornerProof.Search := .done
def c29975 : Cut := ⟨29975,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def f29975 : AnnotatedLeaf := [⟨⟨16991455501807067,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10645606349220181,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32591470287888056,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11829061899012629,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t29975 : CornerProof.Search := .done
def c29976 : Cut := ⟨29976,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def f29976 : AnnotatedLeaf := [⟨⟨16991455501807067,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10645606349220181,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32591470287888056,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11829061899012629,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t29976 : CornerProof.Search := .done
def c29982 : Cut := ⟨29982,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f29982 : AnnotatedLeaf := [⟨⟨37825845282017679,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8661359472012943,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10522917764438961,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15047471519458351,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t29982 : CornerProof.Search := .done
def cuts : List Cut := [c29852,c29873,c29889,c29903,c29904,c29923,c29930,c29936,c29954,c29961,c29965,c29968,c29971,c29972,c29973,c29975,c29976,c29982]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29852,t29852,c29852.box),(f29873,t29873,c29873.box),(f29889,t29889,c29889.box),(f29903,t29903,c29903.box),(f29904,t29904,c29904.box),(f29923,t29923,c29923.box),(f29930,t29930,c29930.box),(f29936,t29936,c29936.box),(f29954,t29954,c29954.box),(f29961,t29961,c29961.box),(f29965,t29965,c29965.box),(f29968,t29968,c29968.box),(f29971,t29971,c29971.box),(f29972,t29972,c29972.box),(f29973,t29973,c29973.box),(f29975,t29975,c29975.box),(f29976,t29976,c29976.box),(f29982,t29982,c29982.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29852 : FifthStrict.CornerKernel.rawCheck f29852 t29852 c29852.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29852 : StrictCut c29852 := physical c29852 f29852 t29852 check29852
theorem check29873 : FifthStrict.CornerKernel.rawCheck f29873 t29873 c29873.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29873 : StrictCut c29873 := physical c29873 f29873 t29873 check29873
theorem check29889 : FifthStrict.CornerKernel.rawCheck f29889 t29889 c29889.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29889 : StrictCut c29889 := physical c29889 f29889 t29889 check29889
theorem check29903 : FifthStrict.CornerKernel.rawCheck f29903 t29903 c29903.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29903 : StrictCut c29903 := physical c29903 f29903 t29903 check29903
theorem check29904 : FifthStrict.CornerKernel.rawCheck f29904 t29904 c29904.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29904 : StrictCut c29904 := physical c29904 f29904 t29904 check29904
theorem check29923 : FifthStrict.CornerKernel.rawCheck f29923 t29923 c29923.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29923 : StrictCut c29923 := physical c29923 f29923 t29923 check29923
theorem check29930 : FifthStrict.CornerKernel.rawCheck f29930 t29930 c29930.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29930 : StrictCut c29930 := physical c29930 f29930 t29930 check29930
theorem check29936 : FifthStrict.CornerKernel.rawCheck f29936 t29936 c29936.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29936 : StrictCut c29936 := physical c29936 f29936 t29936 check29936
theorem check29954 : FifthStrict.CornerKernel.rawCheck f29954 t29954 c29954.box = true := check_of_batch batchCheckOK 8 rfl
theorem area29954 : StrictCut c29954 := physical c29954 f29954 t29954 check29954
theorem check29961 : FifthStrict.CornerKernel.rawCheck f29961 t29961 c29961.box = true := check_of_batch batchCheckOK 9 rfl
theorem area29961 : StrictCut c29961 := physical c29961 f29961 t29961 check29961
theorem check29965 : FifthStrict.CornerKernel.rawCheck f29965 t29965 c29965.box = true := check_of_batch batchCheckOK 10 rfl
theorem area29965 : StrictCut c29965 := physical c29965 f29965 t29965 check29965
theorem check29968 : FifthStrict.CornerKernel.rawCheck f29968 t29968 c29968.box = true := check_of_batch batchCheckOK 11 rfl
theorem area29968 : StrictCut c29968 := physical c29968 f29968 t29968 check29968
theorem check29971 : FifthStrict.CornerKernel.rawCheck f29971 t29971 c29971.box = true := check_of_batch batchCheckOK 12 rfl
theorem area29971 : StrictCut c29971 := physical c29971 f29971 t29971 check29971
theorem check29972 : FifthStrict.CornerKernel.rawCheck f29972 t29972 c29972.box = true := check_of_batch batchCheckOK 13 rfl
theorem area29972 : StrictCut c29972 := physical c29972 f29972 t29972 check29972
theorem check29973 : FifthStrict.CornerKernel.rawCheck f29973 t29973 c29973.box = true := check_of_batch batchCheckOK 14 rfl
theorem area29973 : StrictCut c29973 := physical c29973 f29973 t29973 check29973
theorem check29975 : FifthStrict.CornerKernel.rawCheck f29975 t29975 c29975.box = true := check_of_batch batchCheckOK 15 rfl
theorem area29975 : StrictCut c29975 := physical c29975 f29975 t29975 check29975
theorem check29976 : FifthStrict.CornerKernel.rawCheck f29976 t29976 c29976.box = true := check_of_batch batchCheckOK 16 rfl
theorem area29976 : StrictCut c29976 := physical c29976 f29976 t29976 check29976
theorem check29982 : FifthStrict.CornerKernel.rawCheck f29982 t29982 c29982.box = true := check_of_batch batchCheckOK 17 rfl
theorem area29982 : StrictCut c29982 := physical c29982 f29982 t29982 check29982
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29852
  · exact area29873
  · exact area29889
  · exact area29903
  · exact area29904
  · exact area29923
  · exact area29930
  · exact area29936
  · exact area29954
  · exact area29961
  · exact area29965
  · exact area29968
  · exact area29971
  · exact area29972
  · exact area29973
  · exact area29975
  · exact area29976
  · exact area29982
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0548
