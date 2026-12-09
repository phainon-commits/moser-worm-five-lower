import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0421
def c4694 : Cut := ⟨4694,[(71067360526655314,71355590902807024),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7623028441388459,-7534522176590841),(-14361341137461124,-14073110761309414),(-9106757289762995,-8818526913611285),(-3128784976958787,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4694 : AnnotatedLeaf := [⟨⟨1551068750876796,[12, 0, 6, 2, 10, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨8035133015739713,[12, 0, 6, 2, 10, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨35973155874230136,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨26498236397081289,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t4694 : CornerProof.Search := .done
def c4698 : Cut := ⟨4698,[(71067360526655314,71355590902807024),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7623028441388459,-7534522176590841),(-14073110761309414,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f4698 : AnnotatedLeaf := [⟨⟨11356243014009595,[0, 6, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩,⟨⟨13302346697608551,[0, 6, 2, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨11446262764711308,[0, 6, 2, 7, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨35952741561598480,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4698 : CornerProof.Search := .done
def c4700 : Cut := ⟨4700,[(71067360526655314,71355590902807024),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-13647261152147355,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f4700 : AnnotatedLeaf := [⟨⟨11356243014009595,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13302346697608551,[0, 6, 2, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨11446262764711308,[0, 6, 2, 7, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨35952741561598480,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4700 : CornerProof.Search := .done
def c4702 : Cut := ⟨4702,[(71067360526655314,71355590902807024),(344604553604916212,344869090411386463),(3886116453789807,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f4702 : AnnotatedLeaf := [⟨⟨11356243014009595,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13302346697608551,[0, 6, 2, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨11446262764711308,[0, 6, 2, 7, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨35952741561598480,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4702 : CornerProof.Search := .done
def c4703 : Cut := ⟨4703,[(71331897332953441,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13768465016442098),(-9149062643003164,-8879972565267777),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4703 : AnnotatedLeaf := [⟨⟨12905330179501261,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4719206680594281,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8719017941091802,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨45714039236740590,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4703 : CornerProof.Search := .done
def c4704 : Cut := ⟨4704,[(71331897332953441,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13768465016442098),(-8879972565267777,-8610882487532389),(-14947728187859425,-13598483966856393),(-9687242798473938,-9076074064850264),(-4079545190056918,-2719696793371279),(-3869445241824666,-2152720621883098)]⟩
def f4704 : AnnotatedLeaf := [⟨⟨12905330179501261,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4719206680594281,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8719017941091802,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨45714039236740590,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4704 : CornerProof.Search := .done
def c4705 : Cut := ⟨4705,[(71331897332953441,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-8879972565267777,-8610882487532389),(-14278408165199213,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4705 : AnnotatedLeaf := [⟨⟨9768880954042365,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨13484589301374478,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7695166007644709,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨41108957774866382,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4705 : CornerProof.Search := .done
def c4706 : Cut := ⟨4706,[(71331897332953441,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13768465016442098,-13598483966856393),(-9149062643003164,-8879972565267777),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4706 : AnnotatedLeaf := [⟨⟨12905330179501261,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4719206680594281,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8719017941091802,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨45714039236740590,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4706 : CornerProof.Search := .done
def c4717 : Cut := ⟨4717,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f4717 : AnnotatedLeaf := [⟨⟨14045947430485898,[0, 9, 8, 10, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11678581359252245,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29027168996860468,[0, 9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17305896251329323,[0, 9, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t4717 : CornerProof.Search := .done
def c4718 : Cut := ⟨4718,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def f4718 : AnnotatedLeaf := [⟨⟨1367946625420388,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨36270493249404332,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨14648599605012634,[0, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨19770554558090581,[0, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t4718 : CornerProof.Search := .done
def c4727 : Cut := ⟨4727,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]⟩
def f4727 : AnnotatedLeaf := [⟨⟨167807292817769,[0, 9, 2, 5, 3, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨18541091405967511,[0, 9, 2, 10, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨13985233156886654,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨39363462182256000,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t4727 : CornerProof.Search := .done
def c4737 : Cut := ⟨4737,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f4737 : AnnotatedLeaf := [⟨⟨31429260590838981,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11739090654720775,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5723995436412889,[0, 9, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) .terminal)⟩,⟨⟨23165247355955288,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t4737 : CornerProof.Search := .done
def c4743 : Cut := ⟨4743,[(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8341792409797000,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f4743 : AnnotatedLeaf := [⟨⟨2873279844900559,[0, 9, 8, 5, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8529268543315556,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨35974526986129490,[0, 9, 2, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24680518663582329,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩]
def t4743 : CornerProof.Search := .done
def c4744 : Cut := ⟨4744,[(1179039625338073,2358079250676146),(124683440379501259,125567720098504814),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8341792409797000,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f4744 : AnnotatedLeaf := [⟨⟨2873279844900559,[0, 9, 8, 5, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8529268543315556,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨35974526986129490,[0, 9, 2, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24680518663582329,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩]
def t4744 : CornerProof.Search := .done
def c4747 : Cut := ⟨4747,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-8341792409797002),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4747 : AnnotatedLeaf := [⟨⟨6796278225352897,[0, 9, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨17513535053921948,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨9593892194991,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47738186866458098,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4747 : CornerProof.Search := .done
def c4757 : Cut := ⟨4757,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f4757 : AnnotatedLeaf := [⟨⟨43894483331568651,[9, 6, 2, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨24299394255569700,[12, 9, 6, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨2079509892247290,[6, 2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨1784206558542294,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩]
def t4757 : CornerProof.Search := .done
def c4764 : Cut := ⟨4764,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4764 : AnnotatedLeaf := [⟨⟨6796278225352897,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17513535053921948,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9593892194991,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47738186866458098,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4764 : CornerProof.Search := .done
def c4768 : Cut := ⟨4768,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f4768 : AnnotatedLeaf := [⟨⟨14212182498491547,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6589062771842501,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17530507482108107,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨33725841285485779,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4768 : CornerProof.Search := .done
def cuts : List Cut := [c4694,c4698,c4700,c4702,c4703,c4704,c4705,c4706,c4717,c4718,c4727,c4737,c4743,c4744,c4747,c4757,c4764,c4768]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4694,t4694,c4694.box),(f4698,t4698,c4698.box),(f4700,t4700,c4700.box),(f4702,t4702,c4702.box),(f4703,t4703,c4703.box),(f4704,t4704,c4704.box),(f4705,t4705,c4705.box),(f4706,t4706,c4706.box),(f4717,t4717,c4717.box),(f4718,t4718,c4718.box),(f4727,t4727,c4727.box),(f4737,t4737,c4737.box),(f4743,t4743,c4743.box),(f4744,t4744,c4744.box),(f4747,t4747,c4747.box),(f4757,t4757,c4757.box),(f4764,t4764,c4764.box),(f4768,t4768,c4768.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4694 : FifthStrict.CornerKernel.rawCheck f4694 t4694 c4694.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4694 : StrictCut c4694 := physical c4694 f4694 t4694 check4694
theorem check4698 : FifthStrict.CornerKernel.rawCheck f4698 t4698 c4698.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4698 : StrictCut c4698 := physical c4698 f4698 t4698 check4698
theorem check4700 : FifthStrict.CornerKernel.rawCheck f4700 t4700 c4700.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4700 : StrictCut c4700 := physical c4700 f4700 t4700 check4700
theorem check4702 : FifthStrict.CornerKernel.rawCheck f4702 t4702 c4702.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4702 : StrictCut c4702 := physical c4702 f4702 t4702 check4702
theorem check4703 : FifthStrict.CornerKernel.rawCheck f4703 t4703 c4703.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4703 : StrictCut c4703 := physical c4703 f4703 t4703 check4703
theorem check4704 : FifthStrict.CornerKernel.rawCheck f4704 t4704 c4704.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4704 : StrictCut c4704 := physical c4704 f4704 t4704 check4704
theorem check4705 : FifthStrict.CornerKernel.rawCheck f4705 t4705 c4705.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4705 : StrictCut c4705 := physical c4705 f4705 t4705 check4705
theorem check4706 : FifthStrict.CornerKernel.rawCheck f4706 t4706 c4706.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4706 : StrictCut c4706 := physical c4706 f4706 t4706 check4706
theorem check4717 : FifthStrict.CornerKernel.rawCheck f4717 t4717 c4717.box = true := check_of_batch batchCheckOK 8 rfl
theorem area4717 : StrictCut c4717 := physical c4717 f4717 t4717 check4717
theorem check4718 : FifthStrict.CornerKernel.rawCheck f4718 t4718 c4718.box = true := check_of_batch batchCheckOK 9 rfl
theorem area4718 : StrictCut c4718 := physical c4718 f4718 t4718 check4718
theorem check4727 : FifthStrict.CornerKernel.rawCheck f4727 t4727 c4727.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4727 : StrictCut c4727 := physical c4727 f4727 t4727 check4727
theorem check4737 : FifthStrict.CornerKernel.rawCheck f4737 t4737 c4737.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4737 : StrictCut c4737 := physical c4737 f4737 t4737 check4737
theorem check4743 : FifthStrict.CornerKernel.rawCheck f4743 t4743 c4743.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4743 : StrictCut c4743 := physical c4743 f4743 t4743 check4743
theorem check4744 : FifthStrict.CornerKernel.rawCheck f4744 t4744 c4744.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4744 : StrictCut c4744 := physical c4744 f4744 t4744 check4744
theorem check4747 : FifthStrict.CornerKernel.rawCheck f4747 t4747 c4747.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4747 : StrictCut c4747 := physical c4747 f4747 t4747 check4747
theorem check4757 : FifthStrict.CornerKernel.rawCheck f4757 t4757 c4757.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4757 : StrictCut c4757 := physical c4757 f4757 t4757 check4757
theorem check4764 : FifthStrict.CornerKernel.rawCheck f4764 t4764 c4764.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4764 : StrictCut c4764 := physical c4764 f4764 t4764 check4764
theorem check4768 : FifthStrict.CornerKernel.rawCheck f4768 t4768 c4768.box = true := check_of_batch batchCheckOK 17 rfl
theorem area4768 : StrictCut c4768 := physical c4768 f4768 t4768 check4768
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4694
  · exact area4698
  · exact area4700
  · exact area4702
  · exact area4703
  · exact area4704
  · exact area4705
  · exact area4706
  · exact area4717
  · exact area4718
  · exact area4727
  · exact area4737
  · exact area4743
  · exact area4744
  · exact area4747
  · exact area4757
  · exact area4764
  · exact area4768
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0421
