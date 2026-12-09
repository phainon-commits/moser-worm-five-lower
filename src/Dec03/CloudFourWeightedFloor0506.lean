import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0506
def c19606 : Cut := ⟨19606,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f19606 : AnnotatedLeaf := [⟨⟨11257547384879204,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32717877793914372,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨26148690170401381,[4, 0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1933478688732977,[4, 0, 9, 6, 2, 7, 1, 8]⟩,(.rotate 5 .terminal)⟩]
def t19606 : CornerProof.Search := .done
def c19608 : Cut := ⟨19608,[(72510936958291515,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-12918559768513574),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-43956573515016)]⟩
def f19608 : AnnotatedLeaf := [⟨⟨537509299807790,[6, 2, 7, 1, 12, 0, 9]⟩,.terminal⟩,⟨⟨971415704013720,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.rotate 3 .terminal)⟩,⟨⟨52452241078223958,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨18096427955882466,[2, 7, 1, 3, 12, 0, 9, 6]⟩,.terminal⟩]
def t19608 : CornerProof.Search := .done
def c19612 : Cut := ⟨19612,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-17678029156913310,-16998104958570491),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f19612 : AnnotatedLeaf := [⟨⟨24694083361544781,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27422611749814130,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11209009472850397,[0, 9, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8731889453718627,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t19612 : CornerProof.Search := .done
def c19613 : Cut := ⟨19613,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f19613 : AnnotatedLeaf := [⟨⟨4750851498311184,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨54638877643958992,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10361374376904039,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2306490518753718,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19613 : CornerProof.Search := .done
def c19616 : Cut := ⟨19616,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f19616 : AnnotatedLeaf := [⟨⟨45065877810384832,[4, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7791268003625263,[2, 7, 10, 1, 3, 4, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨9932740148990136,[4, 0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9267708074927704,[4, 0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t19616 : CornerProof.Search := .done
def c19618 : Cut := ⟨19618,[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-4079545190056918,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f19618 : AnnotatedLeaf := [⟨⟨4750851498311184,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨54638877643958992,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10361374376904039,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2306490518753718,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19618 : CornerProof.Search := .done
def c19642 : Cut := ⟨19642,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(1768559438007110,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f19642 : AnnotatedLeaf := [⟨⟨14709844092374042,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18876773418634364,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17113507086934074,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨21357469439985454,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩]
def t19642 : CornerProof.Search := .done
def c19643 : Cut := ⟨19643,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f19643 : AnnotatedLeaf := [⟨⟨11872111111431410,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2891966321697667,[6, 2, 7, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨50946976426231688,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6346540178567170,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩]
def t19643 : CornerProof.Search := .done
def c19645 : Cut := ⟨19645,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f19645 : AnnotatedLeaf := [⟨⟨11872111111431410,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2891966321697667,[6, 2, 7, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨50946976426231688,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6346540178567170,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩]
def t19645 : CornerProof.Search := .done
def c19650 : Cut := ⟨19650,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def f19650 : AnnotatedLeaf := [⟨⟨11872111111431410,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2891966321697667,[6, 2, 7, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨50946976426231688,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6346540178567170,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩]
def t19650 : CornerProof.Search := .done
def c19662 : Cut := ⟨19662,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(7074237752028440,8842797190035550),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f19662 : AnnotatedLeaf := [⟨⟨4650671482644916,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨12062743451498531,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨25870785745681589,[2, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨29473393358102898,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t19662 : CornerProof.Search := .done
def c19680 : Cut := ⟨19680,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f19680 : AnnotatedLeaf := [⟨⟨19010830735676811,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22723457107654328,[0, 9, 6, 2, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11718815581574451,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18604490613022344,[6, 2, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t19680 : CornerProof.Search := .done
def c19746 : Cut := ⟨19746,[(0,4716158501352293),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19746 : AnnotatedLeaf := [⟨⟨3577388611006928,[9, 2, 6, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34791074353431877,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13023611376949175,[9, 2, 6, 10, 1, 7, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20665519696539954,[9, 6, 1, 11, 4, 12]⟩,.terminal⟩]
def t19746 : CornerProof.Search := .done
def c19779 : Cut := ⟨19779,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]⟩
def f19779 : AnnotatedLeaf := [⟨⟨36260763276220627,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20243849135729361,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14159344812352011,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1393636813625936,[2, 7, 10, 1, 12, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t19779 : CornerProof.Search := .done
def c19791 : Cut := ⟨19791,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19791 : AnnotatedLeaf := [⟨⟨15402023287864479,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5181150554810480,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16822713117759275,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨34651707077493700,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t19791 : CornerProof.Search := .done
def c19792 : Cut := ⟨19792,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19792 : AnnotatedLeaf := [⟨⟨5264088773490541,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6985359939385527,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10242093478325385,[2, 7, 1, 11, 12, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨49566051846726481,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t19792 : CornerProof.Search := .done
def c19794 : Cut := ⟨19794,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19794 : AnnotatedLeaf := [⟨⟨24302224413089109,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11522272501533425,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22416476674599124,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13816620448706276,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t19794 : CornerProof.Search := .done
def c19795 : Cut := ⟨19795,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19795 : AnnotatedLeaf := [⟨⟨15402023287864479,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5181150554810480,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16822713117759275,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨34651707077493700,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t19795 : CornerProof.Search := .done
def cuts : List Cut := [c19606,c19608,c19612,c19613,c19616,c19618,c19642,c19643,c19645,c19650,c19662,c19680,c19746,c19779,c19791,c19792,c19794,c19795]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19606,t19606,c19606.box),(f19608,t19608,c19608.box),(f19612,t19612,c19612.box),(f19613,t19613,c19613.box),(f19616,t19616,c19616.box),(f19618,t19618,c19618.box),(f19642,t19642,c19642.box),(f19643,t19643,c19643.box),(f19645,t19645,c19645.box),(f19650,t19650,c19650.box),(f19662,t19662,c19662.box),(f19680,t19680,c19680.box),(f19746,t19746,c19746.box),(f19779,t19779,c19779.box),(f19791,t19791,c19791.box),(f19792,t19792,c19792.box),(f19794,t19794,c19794.box),(f19795,t19795,c19795.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19606 : FifthStrict.CornerKernel.rawCheck f19606 t19606 c19606.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19606 : StrictCut c19606 := physical c19606 f19606 t19606 check19606
theorem check19608 : FifthStrict.CornerKernel.rawCheck f19608 t19608 c19608.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19608 : StrictCut c19608 := physical c19608 f19608 t19608 check19608
theorem check19612 : FifthStrict.CornerKernel.rawCheck f19612 t19612 c19612.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19612 : StrictCut c19612 := physical c19612 f19612 t19612 check19612
theorem check19613 : FifthStrict.CornerKernel.rawCheck f19613 t19613 c19613.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19613 : StrictCut c19613 := physical c19613 f19613 t19613 check19613
theorem check19616 : FifthStrict.CornerKernel.rawCheck f19616 t19616 c19616.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19616 : StrictCut c19616 := physical c19616 f19616 t19616 check19616
theorem check19618 : FifthStrict.CornerKernel.rawCheck f19618 t19618 c19618.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19618 : StrictCut c19618 := physical c19618 f19618 t19618 check19618
theorem check19642 : FifthStrict.CornerKernel.rawCheck f19642 t19642 c19642.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19642 : StrictCut c19642 := physical c19642 f19642 t19642 check19642
theorem check19643 : FifthStrict.CornerKernel.rawCheck f19643 t19643 c19643.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19643 : StrictCut c19643 := physical c19643 f19643 t19643 check19643
theorem check19645 : FifthStrict.CornerKernel.rawCheck f19645 t19645 c19645.box = true := check_of_batch batchCheckOK 8 rfl
theorem area19645 : StrictCut c19645 := physical c19645 f19645 t19645 check19645
theorem check19650 : FifthStrict.CornerKernel.rawCheck f19650 t19650 c19650.box = true := check_of_batch batchCheckOK 9 rfl
theorem area19650 : StrictCut c19650 := physical c19650 f19650 t19650 check19650
theorem check19662 : FifthStrict.CornerKernel.rawCheck f19662 t19662 c19662.box = true := check_of_batch batchCheckOK 10 rfl
theorem area19662 : StrictCut c19662 := physical c19662 f19662 t19662 check19662
theorem check19680 : FifthStrict.CornerKernel.rawCheck f19680 t19680 c19680.box = true := check_of_batch batchCheckOK 11 rfl
theorem area19680 : StrictCut c19680 := physical c19680 f19680 t19680 check19680
theorem check19746 : FifthStrict.CornerKernel.rawCheck f19746 t19746 c19746.box = true := check_of_batch batchCheckOK 12 rfl
theorem area19746 : StrictCut c19746 := physical c19746 f19746 t19746 check19746
theorem check19779 : FifthStrict.CornerKernel.rawCheck f19779 t19779 c19779.box = true := check_of_batch batchCheckOK 13 rfl
theorem area19779 : StrictCut c19779 := physical c19779 f19779 t19779 check19779
theorem check19791 : FifthStrict.CornerKernel.rawCheck f19791 t19791 c19791.box = true := check_of_batch batchCheckOK 14 rfl
theorem area19791 : StrictCut c19791 := physical c19791 f19791 t19791 check19791
theorem check19792 : FifthStrict.CornerKernel.rawCheck f19792 t19792 c19792.box = true := check_of_batch batchCheckOK 15 rfl
theorem area19792 : StrictCut c19792 := physical c19792 f19792 t19792 check19792
theorem check19794 : FifthStrict.CornerKernel.rawCheck f19794 t19794 c19794.box = true := check_of_batch batchCheckOK 16 rfl
theorem area19794 : StrictCut c19794 := physical c19794 f19794 t19794 check19794
theorem check19795 : FifthStrict.CornerKernel.rawCheck f19795 t19795 c19795.box = true := check_of_batch batchCheckOK 17 rfl
theorem area19795 : StrictCut c19795 := physical c19795 f19795 t19795 check19795
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19606
  · exact area19608
  · exact area19612
  · exact area19613
  · exact area19616
  · exact area19618
  · exact area19642
  · exact area19643
  · exact area19645
  · exact area19650
  · exact area19662
  · exact area19680
  · exact area19746
  · exact area19779
  · exact area19791
  · exact area19792
  · exact area19794
  · exact area19795
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0506
