import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0622
def c9021 : Cut := ⟨9021,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-7534522176590841),(-12918559768513574,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f9021 : AnnotatedLeaf := [⟨⟨15131129233131223,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨6509635192634333,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23029653004237111,[6, 2, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨22710747638564765,[0, 9, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4676428969360502,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t9021 : CornerProof.Search := .done
def c9022 : Cut := ⟨9022,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-7534522176590841),(-12918559768513574,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f9022 : AnnotatedLeaf := [⟨⟨13552498309998362,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1867079921736434,[0, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14281562994514215,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18684102706535106,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23672350105143817,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9022 : CornerProof.Search := .done
def c9080 : Cut := ⟨9080,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9080 : AnnotatedLeaf := [⟨⟨32257887838597302,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1567021219765861,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8723210756311894,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8180678034473385,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21328796188779492,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t9080 : CornerProof.Search := .done
def c9081 : Cut := ⟨9081,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9081 : AnnotatedLeaf := [⟨⟨19593088541013675,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4261549021944202,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17447285085724445,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18040336234957024,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12715335154288588,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t9081 : CornerProof.Search := .done
def c9082 : Cut := ⟨9082,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9082 : AnnotatedLeaf := [⟨⟨19593088541013675,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4261549021944202,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17447285085724445,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18040336234957024,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12715335154288588,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t9082 : CornerProof.Search := .done
def c9083 : Cut := ⟨9083,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9083 : AnnotatedLeaf := [⟨⟨19593088541013675,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4261549021944202,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17447285085724445,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18040336234957024,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12715335154288588,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t9083 : CornerProof.Search := .done
def c9084 : Cut := ⟨9084,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9084 : AnnotatedLeaf := [⟨⟨19593088541013675,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4261549021944202,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17447285085724445,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18040336234957024,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12715335154288588,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t9084 : CornerProof.Search := .done
def c9085 : Cut := ⟨9085,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9085 : AnnotatedLeaf := [⟨⟨19593088541013675,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4261549021944202,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17447285085724445,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18040336234957024,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12715335154288588,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t9085 : CornerProof.Search := .done
def c9089 : Cut := ⟨9089,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9089 : AnnotatedLeaf := [⟨⟨19593088541013675,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4261549021944202,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨17447285085724445,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18040336234957024,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12715335154288588,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t9089 : CornerProof.Search := .done
def c9093 : Cut := ⟨9093,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9093 : AnnotatedLeaf := [⟨⟨19593088541013675,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4261549021944202,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨17447285085724445,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18040336234957024,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12715335154288588,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t9093 : CornerProof.Search := .done
def c9181 : Cut := ⟨9181,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f9181 : AnnotatedLeaf := [⟨⟨5381548122767963,[4, 7, 0, 2, 8, 5, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨28189712512285413,[4, 7, 0, 2, 5, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨21287107772193695,[4, 7, 12, 0, 2, 5, 1, 11, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨7020808449578895,[9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10178417181101968,[9, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t9181 : CornerProof.Search := .done
def c9228 : Cut := ⟨9228,[(66026219018932111,70742377520284405),(208247873825337209,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9228 : AnnotatedLeaf := [⟨⟨1528833794969324,[0, 7, 8, 1, 3, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨887672168691275,[0, 9, 2, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18599199640064921,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27602976663492270,[8, 10, 11, 6, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨23438911770710144,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9228 : CornerProof.Search := .done
def c9252 : Cut := ⟨9252,[(70742377520284405,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9252 : AnnotatedLeaf := [⟨⟨5575263944908592,[0, 9, 7, 8, 10, 1, 11, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨36959674993097979,[0, 9, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9491718264046909,[0, 7, 8, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨930085628829970,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19100851207044484,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9252 : CornerProof.Search := .done
def c9253 : Cut := ⟨9253,[(70742377520284405,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9253 : AnnotatedLeaf := [⟨⟨5575263944908592,[0, 9, 7, 8, 10, 1, 11, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨36959674993097979,[0, 9, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9491718264046909,[0, 7, 8, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨930085628829970,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19100851207044484,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9253 : CornerProof.Search := .done
def c9254 : Cut := ⟨9254,[(70742377520284405,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9254 : AnnotatedLeaf := [⟨⟨20050627005790882,[2, 1, 3, 6, 0, 9, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨15378950446253534,[0, 9, 7, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26502238692026938,[0, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1621927738895497,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8503850154961083,[0, 9, 8, 1, 11, 6]⟩,(.rotate 5 .terminal)⟩]
def t9254 : CornerProof.Search := .done
def c9255 : Cut := ⟨9255,[(70742377520284405,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9255 : AnnotatedLeaf := [⟨⟨5575263944908592,[0, 9, 7, 8, 10, 1, 11, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨36959674993097979,[0, 9, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9491718264046909,[0, 7, 8, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨930085628829970,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19100851207044484,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9255 : CornerProof.Search := .done
def c9261 : Cut := ⟨9261,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f9261 : AnnotatedLeaf := [⟨⟨1489002230482603,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨530559848728481,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23959404236802804,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨23064535676194961,[2, 7, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23014092045719085,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9261 : CornerProof.Search := .done
def c9262 : Cut := ⟨9262,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(0,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f9262 : AnnotatedLeaf := [⟨⟨1489002230482603,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨530559848728481,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23959404236802804,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨23064535676194961,[2, 7, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23014092045719085,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9262 : CornerProof.Search := .done
def cuts : List Cut := [c9021,c9022,c9080,c9081,c9082,c9083,c9084,c9085,c9089,c9093,c9181,c9228,c9252,c9253,c9254,c9255,c9261,c9262]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9021,t9021,c9021.box),(f9022,t9022,c9022.box),(f9080,t9080,c9080.box),(f9081,t9081,c9081.box),(f9082,t9082,c9082.box),(f9083,t9083,c9083.box),(f9084,t9084,c9084.box),(f9085,t9085,c9085.box),(f9089,t9089,c9089.box),(f9093,t9093,c9093.box),(f9181,t9181,c9181.box),(f9228,t9228,c9228.box),(f9252,t9252,c9252.box),(f9253,t9253,c9253.box),(f9254,t9254,c9254.box),(f9255,t9255,c9255.box),(f9261,t9261,c9261.box),(f9262,t9262,c9262.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9021 : FifthStrict.CornerKernel.rawCheck f9021 t9021 c9021.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9021 : StrictCut c9021 := physical c9021 f9021 t9021 check9021
theorem check9022 : FifthStrict.CornerKernel.rawCheck f9022 t9022 c9022.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9022 : StrictCut c9022 := physical c9022 f9022 t9022 check9022
theorem check9080 : FifthStrict.CornerKernel.rawCheck f9080 t9080 c9080.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9080 : StrictCut c9080 := physical c9080 f9080 t9080 check9080
theorem check9081 : FifthStrict.CornerKernel.rawCheck f9081 t9081 c9081.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9081 : StrictCut c9081 := physical c9081 f9081 t9081 check9081
theorem check9082 : FifthStrict.CornerKernel.rawCheck f9082 t9082 c9082.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9082 : StrictCut c9082 := physical c9082 f9082 t9082 check9082
theorem check9083 : FifthStrict.CornerKernel.rawCheck f9083 t9083 c9083.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9083 : StrictCut c9083 := physical c9083 f9083 t9083 check9083
theorem check9084 : FifthStrict.CornerKernel.rawCheck f9084 t9084 c9084.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9084 : StrictCut c9084 := physical c9084 f9084 t9084 check9084
theorem check9085 : FifthStrict.CornerKernel.rawCheck f9085 t9085 c9085.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9085 : StrictCut c9085 := physical c9085 f9085 t9085 check9085
theorem check9089 : FifthStrict.CornerKernel.rawCheck f9089 t9089 c9089.box = true := check_of_batch batchCheckOK 8 rfl
theorem area9089 : StrictCut c9089 := physical c9089 f9089 t9089 check9089
theorem check9093 : FifthStrict.CornerKernel.rawCheck f9093 t9093 c9093.box = true := check_of_batch batchCheckOK 9 rfl
theorem area9093 : StrictCut c9093 := physical c9093 f9093 t9093 check9093
theorem check9181 : FifthStrict.CornerKernel.rawCheck f9181 t9181 c9181.box = true := check_of_batch batchCheckOK 10 rfl
theorem area9181 : StrictCut c9181 := physical c9181 f9181 t9181 check9181
theorem check9228 : FifthStrict.CornerKernel.rawCheck f9228 t9228 c9228.box = true := check_of_batch batchCheckOK 11 rfl
theorem area9228 : StrictCut c9228 := physical c9228 f9228 t9228 check9228
theorem check9252 : FifthStrict.CornerKernel.rawCheck f9252 t9252 c9252.box = true := check_of_batch batchCheckOK 12 rfl
theorem area9252 : StrictCut c9252 := physical c9252 f9252 t9252 check9252
theorem check9253 : FifthStrict.CornerKernel.rawCheck f9253 t9253 c9253.box = true := check_of_batch batchCheckOK 13 rfl
theorem area9253 : StrictCut c9253 := physical c9253 f9253 t9253 check9253
theorem check9254 : FifthStrict.CornerKernel.rawCheck f9254 t9254 c9254.box = true := check_of_batch batchCheckOK 14 rfl
theorem area9254 : StrictCut c9254 := physical c9254 f9254 t9254 check9254
theorem check9255 : FifthStrict.CornerKernel.rawCheck f9255 t9255 c9255.box = true := check_of_batch batchCheckOK 15 rfl
theorem area9255 : StrictCut c9255 := physical c9255 f9255 t9255 check9255
theorem check9261 : FifthStrict.CornerKernel.rawCheck f9261 t9261 c9261.box = true := check_of_batch batchCheckOK 16 rfl
theorem area9261 : StrictCut c9261 := physical c9261 f9261 t9261 check9261
theorem check9262 : FifthStrict.CornerKernel.rawCheck f9262 t9262 c9262.box = true := check_of_batch batchCheckOK 17 rfl
theorem area9262 : StrictCut c9262 := physical c9262 f9262 t9262 check9262
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9021
  · exact area9022
  · exact area9080
  · exact area9081
  · exact area9082
  · exact area9083
  · exact area9084
  · exact area9085
  · exact area9089
  · exact area9093
  · exact area9181
  · exact area9228
  · exact area9252
  · exact area9253
  · exact area9254
  · exact area9255
  · exact area9261
  · exact area9262
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0622
