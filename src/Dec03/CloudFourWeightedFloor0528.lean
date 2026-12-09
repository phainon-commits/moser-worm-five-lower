import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0528
def c27053 : Cut := ⟨27053,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4142473627362196,-2152720621883098)]⟩
def f27053 : AnnotatedLeaf := [⟨⟨12498550950774057,[2, 7, 10, 1, 11, 12, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23547535495245777,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9956395638373731,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26055111953534370,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27053 : CornerProof.Search := .done
def c27054 : Cut := ⟨27054,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f27054 : AnnotatedLeaf := [⟨⟨13707432022622789,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3900490823870342,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨41447087170198230,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13002584021236574,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t27054 : CornerProof.Search := .done
def c27056 : Cut := ⟨27056,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12578597669342164),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f27056 : AnnotatedLeaf := [⟨⟨12498550950774057,[2, 7, 10, 1, 11, 12, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23547535495245777,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9956395638373731,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26055111953534370,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t27056 : CornerProof.Search := .done
def c27058 : Cut := ⟨27058,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(-13938446066027803,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-12238635570170754),(-10763603109415486,-8896458982495683),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f27058 : AnnotatedLeaf := [⟨⟨18004368452679874,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10239356586788637,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14467922970182685,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29345946028276738,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27058 : CornerProof.Search := .done
def c27060 : Cut := ⟨27060,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f27060 : AnnotatedLeaf := [⟨⟨12498550950774057,[2, 7, 10, 1, 11, 12, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23547535495245777,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9956395638373731,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26055111953534370,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t27060 : CornerProof.Search := .done
def c27062 : Cut := ⟨27062,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-12918559768513574,-12238635570170754),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f27062 : AnnotatedLeaf := [⟨⟨1532410155944204,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1417864161984328,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨23731915650504576,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨45375404069494825,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27062 : CornerProof.Search := .done
def c27063 : Cut := ⟨27063,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f27063 : AnnotatedLeaf := [⟨⟨1532410155944204,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1417864161984328,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨23731915650504576,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨45375404069494825,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27063 : CornerProof.Search := .done
def c27064 : Cut := ⟨27064,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f27064 : AnnotatedLeaf := [⟨⟨1532410155944204,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1417864161984328,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨23731915650504576,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨45375404069494825,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27064 : CornerProof.Search := .done
def c27065 : Cut := ⟨27065,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,10611356628042660),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f27065 : AnnotatedLeaf := [⟨⟨1532410155944204,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1417864161984328,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨23731915650504576,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨45375404069494825,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27065 : CornerProof.Search := .done
def c27066 : Cut := ⟨27066,[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(3537118876014220,10611356628042660),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f27066 : AnnotatedLeaf := [⟨⟨9105261858006455,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨1149116287180892,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨35110713447112143,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26692502445628444,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t27066 : CornerProof.Search := .done
def c27068 : Cut := ⟨27068,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,0),(-4305441243766195,-1482247767790269)]⟩
def f27068 : AnnotatedLeaf := [⟨⟨18004368452679874,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10239356586788637,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14467922970182685,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29345946028276738,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27068 : CornerProof.Search := .done
def c27070 : Cut := ⟨27070,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f27070 : AnnotatedLeaf := [⟨⟨8402651397432958,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11458322562726863,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18170254780100634,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨34026365297667479,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t27070 : CornerProof.Search := .done
def c27072 : Cut := ⟨27072,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f27072 : AnnotatedLeaf := [⟨⟨30773459753611060,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨28536239138991945,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1209387419352648,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨11538507725972281,[0, 9, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t27072 : CornerProof.Search := .done
def c27073 : Cut := ⟨27073,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f27073 : AnnotatedLeaf := [⟨⟨8402651397432958,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11458322562726863,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18170254780100634,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨34026365297667479,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t27073 : CornerProof.Search := .done
def c27075 : Cut := ⟨27075,[(73100456770960552,75458536021636699),(346195509989891795,346637649849393573),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11032693187150874,-10763603109415486),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]⟩
def f27075 : AnnotatedLeaf := [⟨⟨8402651397432958,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11458322562726863,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18170254780100634,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨34026365297667479,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t27075 : CornerProof.Search := .done
def c27076 : Cut := ⟨27076,[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,10611356628042660),(-19037877553598949,-18357953355256130),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f27076 : AnnotatedLeaf := [⟨⟨30232398045728169,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨9044515865080601,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18681015561717841,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨14099664565401322,[4, 0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t27076 : CornerProof.Search := .done
def c27078 : Cut := ⟨27078,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-2152720621883098)]⟩
def f27078 : AnnotatedLeaf := [⟨⟨335100238193681,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13129695274444141,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨14458933136808108,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨44133865388482004,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t27078 : CornerProof.Search := .done
def c27082 : Cut := ⟨27082,[(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-10692111167490756,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-4079545190056918,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f27082 : AnnotatedLeaf := [⟨⟨36560304569169236,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1894275612514933,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17048206837892241,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16554807018351525,[0, 9, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩]
def t27082 : CornerProof.Search := .done
def cuts : List Cut := [c27053,c27054,c27056,c27058,c27060,c27062,c27063,c27064,c27065,c27066,c27068,c27070,c27072,c27073,c27075,c27076,c27078,c27082]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27053,t27053,c27053.box),(f27054,t27054,c27054.box),(f27056,t27056,c27056.box),(f27058,t27058,c27058.box),(f27060,t27060,c27060.box),(f27062,t27062,c27062.box),(f27063,t27063,c27063.box),(f27064,t27064,c27064.box),(f27065,t27065,c27065.box),(f27066,t27066,c27066.box),(f27068,t27068,c27068.box),(f27070,t27070,c27070.box),(f27072,t27072,c27072.box),(f27073,t27073,c27073.box),(f27075,t27075,c27075.box),(f27076,t27076,c27076.box),(f27078,t27078,c27078.box),(f27082,t27082,c27082.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27053 : FifthStrict.CornerKernel.rawCheck f27053 t27053 c27053.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27053 : StrictCut c27053 := physical c27053 f27053 t27053 check27053
theorem check27054 : FifthStrict.CornerKernel.rawCheck f27054 t27054 c27054.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27054 : StrictCut c27054 := physical c27054 f27054 t27054 check27054
theorem check27056 : FifthStrict.CornerKernel.rawCheck f27056 t27056 c27056.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27056 : StrictCut c27056 := physical c27056 f27056 t27056 check27056
theorem check27058 : FifthStrict.CornerKernel.rawCheck f27058 t27058 c27058.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27058 : StrictCut c27058 := physical c27058 f27058 t27058 check27058
theorem check27060 : FifthStrict.CornerKernel.rawCheck f27060 t27060 c27060.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27060 : StrictCut c27060 := physical c27060 f27060 t27060 check27060
theorem check27062 : FifthStrict.CornerKernel.rawCheck f27062 t27062 c27062.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27062 : StrictCut c27062 := physical c27062 f27062 t27062 check27062
theorem check27063 : FifthStrict.CornerKernel.rawCheck f27063 t27063 c27063.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27063 : StrictCut c27063 := physical c27063 f27063 t27063 check27063
theorem check27064 : FifthStrict.CornerKernel.rawCheck f27064 t27064 c27064.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27064 : StrictCut c27064 := physical c27064 f27064 t27064 check27064
theorem check27065 : FifthStrict.CornerKernel.rawCheck f27065 t27065 c27065.box = true := check_of_batch batchCheckOK 8 rfl
theorem area27065 : StrictCut c27065 := physical c27065 f27065 t27065 check27065
theorem check27066 : FifthStrict.CornerKernel.rawCheck f27066 t27066 c27066.box = true := check_of_batch batchCheckOK 9 rfl
theorem area27066 : StrictCut c27066 := physical c27066 f27066 t27066 check27066
theorem check27068 : FifthStrict.CornerKernel.rawCheck f27068 t27068 c27068.box = true := check_of_batch batchCheckOK 10 rfl
theorem area27068 : StrictCut c27068 := physical c27068 f27068 t27068 check27068
theorem check27070 : FifthStrict.CornerKernel.rawCheck f27070 t27070 c27070.box = true := check_of_batch batchCheckOK 11 rfl
theorem area27070 : StrictCut c27070 := physical c27070 f27070 t27070 check27070
theorem check27072 : FifthStrict.CornerKernel.rawCheck f27072 t27072 c27072.box = true := check_of_batch batchCheckOK 12 rfl
theorem area27072 : StrictCut c27072 := physical c27072 f27072 t27072 check27072
theorem check27073 : FifthStrict.CornerKernel.rawCheck f27073 t27073 c27073.box = true := check_of_batch batchCheckOK 13 rfl
theorem area27073 : StrictCut c27073 := physical c27073 f27073 t27073 check27073
theorem check27075 : FifthStrict.CornerKernel.rawCheck f27075 t27075 c27075.box = true := check_of_batch batchCheckOK 14 rfl
theorem area27075 : StrictCut c27075 := physical c27075 f27075 t27075 check27075
theorem check27076 : FifthStrict.CornerKernel.rawCheck f27076 t27076 c27076.box = true := check_of_batch batchCheckOK 15 rfl
theorem area27076 : StrictCut c27076 := physical c27076 f27076 t27076 check27076
theorem check27078 : FifthStrict.CornerKernel.rawCheck f27078 t27078 c27078.box = true := check_of_batch batchCheckOK 16 rfl
theorem area27078 : StrictCut c27078 := physical c27078 f27078 t27078 check27078
theorem check27082 : FifthStrict.CornerKernel.rawCheck f27082 t27082 c27082.box = true := check_of_batch batchCheckOK 17 rfl
theorem area27082 : StrictCut c27082 := physical c27082 f27082 t27082 check27082
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27053
  · exact area27054
  · exact area27056
  · exact area27058
  · exact area27060
  · exact area27062
  · exact area27063
  · exact area27064
  · exact area27065
  · exact area27066
  · exact area27068
  · exact area27070
  · exact area27072
  · exact area27073
  · exact area27075
  · exact area27076
  · exact area27078
  · exact area27082
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0528
