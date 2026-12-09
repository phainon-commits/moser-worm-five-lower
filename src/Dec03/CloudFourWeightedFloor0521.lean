import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0521
def c25824 : Cut := ⟨25824,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-12918559768513574,-12578597669342164),(-8610882487532389,-7534522176590841),(-13768465016442098,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f25824 : AnnotatedLeaf := [⟨⟨24436550817489919,[0, 9, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨22662129682002182,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨9702456534475946,[6, 2, 10, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨15256457003959887,[6, 2, 10, 1, 3, 5, 4, 0, 9]⟩,.terminal⟩]
def t25824 : CornerProof.Search := .done
def c25831 : Cut := ⟨25831,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-10225422953944712,-9687242798473938),(-4079545190056918,-2039772595028460),(-2152720621883098,-1614540466412324)]⟩
def f25831 : AnnotatedLeaf := [⟨⟨17166698489643398,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7462112725321224,[6, 2, 7, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21312789912629455,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26115992910333857,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t25831 : CornerProof.Search := .done
def c25838 : Cut := ⟨25838,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f25838 : AnnotatedLeaf := [⟨⟨13365090500631453,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11012683874150450,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15588097252660650,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨32091722410485381,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t25838 : CornerProof.Search := .done
def c25854 : Cut := ⟨25854,[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,14148475504056880),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f25854 : AnnotatedLeaf := [⟨⟨19622952935384794,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15473624469101770,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18311584707823887,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18649431925617483,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t25854 : CornerProof.Search := .done
def c25855 : Cut := ⟨25855,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-8072702332061615),(-14958332363542032,-14278408165199213),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f25855 : AnnotatedLeaf := [⟨⟨14169021801102679,[4, 0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13499133550270281,[4, 0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨39903777508989844,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4485661177565129,[4, 0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t25855 : CornerProof.Search := .done
def c25856 : Cut := ⟨25856,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f25856 : AnnotatedLeaf := [⟨⟨44285144758729892,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8241083131102524,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6798011275750824,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12733354872344693,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t25856 : CornerProof.Search := .done
def c25860 : Cut := ⟨25860,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f25860 : AnnotatedLeaf := [⟨⟨4652915932584009,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨5382412170759620,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨36648257564048772,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨25374008370535533,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩]
def t25860 : CornerProof.Search := .done
def c25875 : Cut := ⟨25875,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f25875 : AnnotatedLeaf := [⟨⟨3732617238233864,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25653193140734882,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19780712877410077,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22891070781549110,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25875 : CornerProof.Search := .done
def c25876 : Cut := ⟨25876,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f25876 : AnnotatedLeaf := [⟨⟨399682432911244,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28776466475137618,[0, 9, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3495389079531621,[0, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨39386056050347450,[2, 7, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.rotate 9 .terminal)⟩]
def t25876 : CornerProof.Search := .done
def c25884 : Cut := ⟨25884,[(73100456770960552,75458536021636699),(344426950551884685,344869090411386463),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f25884 : AnnotatedLeaf := [⟨⟨36923160167607229,[0, 6, 2, 10, 1, 11, 5, 4]⟩,.terminal⟩,⟨⟨5950107909381864,[0, 6, 2, 10, 1, 5, 4]⟩,.terminal⟩,⟨⟨9167840059375912,[0, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨20016485901562930,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩]
def t25884 : CornerProof.Search := .done
def c25898 : Cut := ⟨25898,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8476337448664696),(-13598483966856393,-12238635570170754),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f25898 : AnnotatedLeaf := [⟨⟨27200947386401121,[6, 2, 7, 1, 3, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37755359157816376,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨862135389709798,[2, 7, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6239152104000640,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.rotate 3 .terminal)⟩]
def t25898 : CornerProof.Search := .done
def c25910 : Cut := ⟨25910,[(0,2358079250676146),(435065621749749076,436834181187756186),(0,14148475504056880),(-19037877553598949,-18357953355256130),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(10763603109415485,14517857801987060),(-5439393586742557,-2719696793371279),(0,6458161865649291)]⟩
def f25910 : AnnotatedLeaf := [⟨⟨8254710158883818,[8, 0, 2, 6, 10, 1, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨50705171151540927,[8, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10095256963153093,[2, 6, 10, 1, 7, 8, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3002455764350096,[8, 0, 2, 6, 10, 1, 11, 4]⟩,(.cut 2 7 true (.side 6 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t25910 : CornerProof.Search := .done
def c25919 : Cut := ⟨25919,[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-8159090380113836,-5439393586742557),(-7803612254326228,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8341792409797002),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f25919 : AnnotatedLeaf := [⟨⟨14627843991510761,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12038485550696039,[0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨7468046956420624,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨37923217539300511,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25919 : CornerProof.Search := .done
def c25930 : Cut := ⟨25930,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f25930 : AnnotatedLeaf := [⟨⟨31064293920703492,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20715986169323606,[0, 6, 2, 7, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨3150474459560649,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17126839488340187,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t25930 : CornerProof.Search := .done
def c25945 : Cut := ⟨25945,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f25945 : AnnotatedLeaf := [⟨⟨12299988324067202,[6, 2, 7, 10, 1, 11, 3, 12, 0]⟩,.terminal⟩,⟨⟨12558965766997713,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨19820741807646869,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨27377898139216150,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t25945 : CornerProof.Search := .done
def c25946 : Cut := ⟨25946,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f25946 : AnnotatedLeaf := [⟨⟨4441814419823426,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨47758238213355251,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3501700319458416,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16355841085290840,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25946 : CornerProof.Search := .done
def c26015 : Cut := ⟨26015,[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1699810495857050,-1359848396685640),(-8072702332061615,-7534522176590841),(-5439393586742557,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f26015 : AnnotatedLeaf := [⟨⟨4428972383042609,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20301859029693991,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨18713565543498277,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28613197081693058,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t26015 : CornerProof.Search := .done
def c26037 : Cut := ⟨26037,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-3229080932824647,-1215456687592662)]⟩
def f26037 : AnnotatedLeaf := [⟨⟨27128402971257873,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17478485357977236,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5850869542354483,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21599836166338342,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t26037 : CornerProof.Search := .done
def cuts : List Cut := [c25824,c25831,c25838,c25854,c25855,c25856,c25860,c25875,c25876,c25884,c25898,c25910,c25919,c25930,c25945,c25946,c26015,c26037]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25824,t25824,c25824.box),(f25831,t25831,c25831.box),(f25838,t25838,c25838.box),(f25854,t25854,c25854.box),(f25855,t25855,c25855.box),(f25856,t25856,c25856.box),(f25860,t25860,c25860.box),(f25875,t25875,c25875.box),(f25876,t25876,c25876.box),(f25884,t25884,c25884.box),(f25898,t25898,c25898.box),(f25910,t25910,c25910.box),(f25919,t25919,c25919.box),(f25930,t25930,c25930.box),(f25945,t25945,c25945.box),(f25946,t25946,c25946.box),(f26015,t26015,c26015.box),(f26037,t26037,c26037.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25824 : FifthStrict.CornerKernel.rawCheck f25824 t25824 c25824.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25824 : StrictCut c25824 := physical c25824 f25824 t25824 check25824
theorem check25831 : FifthStrict.CornerKernel.rawCheck f25831 t25831 c25831.box = true := check_of_batch batchCheckOK 1 rfl
theorem area25831 : StrictCut c25831 := physical c25831 f25831 t25831 check25831
theorem check25838 : FifthStrict.CornerKernel.rawCheck f25838 t25838 c25838.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25838 : StrictCut c25838 := physical c25838 f25838 t25838 check25838
theorem check25854 : FifthStrict.CornerKernel.rawCheck f25854 t25854 c25854.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25854 : StrictCut c25854 := physical c25854 f25854 t25854 check25854
theorem check25855 : FifthStrict.CornerKernel.rawCheck f25855 t25855 c25855.box = true := check_of_batch batchCheckOK 4 rfl
theorem area25855 : StrictCut c25855 := physical c25855 f25855 t25855 check25855
theorem check25856 : FifthStrict.CornerKernel.rawCheck f25856 t25856 c25856.box = true := check_of_batch batchCheckOK 5 rfl
theorem area25856 : StrictCut c25856 := physical c25856 f25856 t25856 check25856
theorem check25860 : FifthStrict.CornerKernel.rawCheck f25860 t25860 c25860.box = true := check_of_batch batchCheckOK 6 rfl
theorem area25860 : StrictCut c25860 := physical c25860 f25860 t25860 check25860
theorem check25875 : FifthStrict.CornerKernel.rawCheck f25875 t25875 c25875.box = true := check_of_batch batchCheckOK 7 rfl
theorem area25875 : StrictCut c25875 := physical c25875 f25875 t25875 check25875
theorem check25876 : FifthStrict.CornerKernel.rawCheck f25876 t25876 c25876.box = true := check_of_batch batchCheckOK 8 rfl
theorem area25876 : StrictCut c25876 := physical c25876 f25876 t25876 check25876
theorem check25884 : FifthStrict.CornerKernel.rawCheck f25884 t25884 c25884.box = true := check_of_batch batchCheckOK 9 rfl
theorem area25884 : StrictCut c25884 := physical c25884 f25884 t25884 check25884
theorem check25898 : FifthStrict.CornerKernel.rawCheck f25898 t25898 c25898.box = true := check_of_batch batchCheckOK 10 rfl
theorem area25898 : StrictCut c25898 := physical c25898 f25898 t25898 check25898
theorem check25910 : FifthStrict.CornerKernel.rawCheck f25910 t25910 c25910.box = true := check_of_batch batchCheckOK 11 rfl
theorem area25910 : StrictCut c25910 := physical c25910 f25910 t25910 check25910
theorem check25919 : FifthStrict.CornerKernel.rawCheck f25919 t25919 c25919.box = true := check_of_batch batchCheckOK 12 rfl
theorem area25919 : StrictCut c25919 := physical c25919 f25919 t25919 check25919
theorem check25930 : FifthStrict.CornerKernel.rawCheck f25930 t25930 c25930.box = true := check_of_batch batchCheckOK 13 rfl
theorem area25930 : StrictCut c25930 := physical c25930 f25930 t25930 check25930
theorem check25945 : FifthStrict.CornerKernel.rawCheck f25945 t25945 c25945.box = true := check_of_batch batchCheckOK 14 rfl
theorem area25945 : StrictCut c25945 := physical c25945 f25945 t25945 check25945
theorem check25946 : FifthStrict.CornerKernel.rawCheck f25946 t25946 c25946.box = true := check_of_batch batchCheckOK 15 rfl
theorem area25946 : StrictCut c25946 := physical c25946 f25946 t25946 check25946
theorem check26015 : FifthStrict.CornerKernel.rawCheck f26015 t26015 c26015.box = true := check_of_batch batchCheckOK 16 rfl
theorem area26015 : StrictCut c26015 := physical c26015 f26015 t26015 check26015
theorem check26037 : FifthStrict.CornerKernel.rawCheck f26037 t26037 c26037.box = true := check_of_batch batchCheckOK 17 rfl
theorem area26037 : StrictCut c26037 := physical c26037 f26037 t26037 check26037
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25824
  · exact area25831
  · exact area25838
  · exact area25854
  · exact area25855
  · exact area25856
  · exact area25860
  · exact area25875
  · exact area25876
  · exact area25884
  · exact area25898
  · exact area25910
  · exact area25919
  · exact area25930
  · exact area25945
  · exact area25946
  · exact area26015
  · exact area26037
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0521
