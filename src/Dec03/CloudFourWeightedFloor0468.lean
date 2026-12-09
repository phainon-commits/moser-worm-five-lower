import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0468
def c11643 : Cut := ⟨11643,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11643 : AnnotatedLeaf := [⟨⟨6810532789113856,[2, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6946547262331954,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39597280204921861,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18703233781560262,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11643 : CornerProof.Search := .done
def c11649 : Cut := ⟨11649,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11649 : AnnotatedLeaf := [⟨⟨6810532789113856,[2, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6946547262331954,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨39597280204921861,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18703233781560262,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11649 : CornerProof.Search := .done
def c11654 : Cut := ⟨11654,[(70152857707615368,70742377520284405),(344869090411386463,345311230270888240),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f11654 : AnnotatedLeaf := [⟨⟨6810532789113856,[2, 10, 1, 8, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨6946547262331954,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39597280204921861,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨18703233781560262,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11654 : CornerProof.Search := .done
def c11661 : Cut := ⟨11661,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f11661 : AnnotatedLeaf := [⟨⟨2975757491986078,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13055339992960466,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17883593097484466,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨38142903455496923,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11661 : CornerProof.Search := .done
def c11666 : Cut := ⟨11666,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f11666 : AnnotatedLeaf := [⟨⟨783947567916687,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨9350927525129587,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15928118015720806,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨45994600929160855,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t11666 : CornerProof.Search := .done
def c11670 : Cut := ⟨11670,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f11670 : AnnotatedLeaf := [⟨⟨16340643362415350,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8195751418658639,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30303497592299266,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17217701664554679,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t11670 : CornerProof.Search := .done
def c11705 : Cut := ⟨11705,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f11705 : AnnotatedLeaf := [⟨⟨1253003738118005,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40024523914916042,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨22545338805643102,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8234727579250785,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t11705 : CornerProof.Search := .done
def c11740 : Cut := ⟨11740,[(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11740 : AnnotatedLeaf := [⟨⟨18005148043789770,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8644351222350372,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7344218791312612,[0, 8, 2, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38063875980475179,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11740 : CornerProof.Search := .done
def c11742 : Cut := ⟨11742,[(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11742 : AnnotatedLeaf := [⟨⟨18005148043789770,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8644351222350372,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7344218791312612,[0, 8, 2, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38063875980475179,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11742 : CornerProof.Search := .done
def c11743 : Cut := ⟨11743,[(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11743 : AnnotatedLeaf := [⟨⟨18005148043789770,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8644351222350372,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7344218791312612,[0, 8, 2, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38063875980475179,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11743 : CornerProof.Search := .done
def c11745 : Cut := ⟨11745,[(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11745 : AnnotatedLeaf := [⟨⟨18005148043789770,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8644351222350372,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7344218791312612,[0, 8, 2, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38063875980475179,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11745 : CornerProof.Search := .done
def c11760 : Cut := ⟨11760,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]⟩
def f11760 : AnnotatedLeaf := [⟨⟨10135600713018236,[0, 2, 5, 11, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4783236198684462,[0, 9, 5, 3, 7]⟩,.terminal⟩,⟨⟨9649501696847849,[0, 2, 5, 3, 7, 12]⟩,(.cut 1 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨47489255429377387,[0, 5, 6, 3, 7]⟩,.terminal⟩]
def t11760 : CornerProof.Search := .done
def c11766 : Cut := ⟨11766,[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f11766 : AnnotatedLeaf := [⟨⟨23049873541075311,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨16654195985750445,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8213545673022583,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨24139978838079595,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t11766 : CornerProof.Search := .done
def c11768 : Cut := ⟨11768,[(66026219018932111,75458536021636699),(157401789982632795,159170349420639905),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11768 : AnnotatedLeaf := [⟨⟨3351847401342102,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨430745669467143,[4, 2, 1, 11, 6]⟩,.terminal⟩,⟨⟨46558191618708352,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21716809348410337,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t11768 : CornerProof.Search := .done
def c11779 : Cut := ⟨11779,[(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f11779 : AnnotatedLeaf := [⟨⟨3614724669704814,[4, 7, 12, 9, 8, 5, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨23346466177668658,[4, 7, 12, 9, 2, 8, 3, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨9382499118229242,[4, 7, 12, 9, 2, 8, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨35713904072325220,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩]
def t11779 : CornerProof.Search := .done
def c11796 : Cut := ⟨11796,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-12918559768513574),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f11796 : AnnotatedLeaf := [⟨⟨4413558619588522,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨39974886464802263,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨15643662736920741,[7, 0, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨12025486216616408,[7, 0, 2, 5, 10, 1, 6, 4]⟩,.terminal⟩]
def t11796 : CornerProof.Search := .done
def c11800 : Cut := ⟨11800,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-12918559768513574,-12238635570170754),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f11800 : AnnotatedLeaf := [⟨⟨4413558619588522,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨39974886464802263,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨15643662736920741,[7, 0, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨12025486216616408,[7, 0, 2, 5, 10, 1, 6, 4]⟩,.terminal⟩]
def t11800 : CornerProof.Search := .done
def c11803 : Cut := ⟨11803,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f11803 : AnnotatedLeaf := [⟨⟨25865421562208623,[7, 12, 0, 2, 3, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15065510504654871,[9, 2, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨29972122197010689,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1154539774053750,[9, 2, 5, 10, 1, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t11803 : CornerProof.Search := .done
def cuts : List Cut := [c11643,c11649,c11654,c11661,c11666,c11670,c11705,c11740,c11742,c11743,c11745,c11760,c11766,c11768,c11779,c11796,c11800,c11803]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11643,t11643,c11643.box),(f11649,t11649,c11649.box),(f11654,t11654,c11654.box),(f11661,t11661,c11661.box),(f11666,t11666,c11666.box),(f11670,t11670,c11670.box),(f11705,t11705,c11705.box),(f11740,t11740,c11740.box),(f11742,t11742,c11742.box),(f11743,t11743,c11743.box),(f11745,t11745,c11745.box),(f11760,t11760,c11760.box),(f11766,t11766,c11766.box),(f11768,t11768,c11768.box),(f11779,t11779,c11779.box),(f11796,t11796,c11796.box),(f11800,t11800,c11800.box),(f11803,t11803,c11803.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11643 : FifthStrict.CornerKernel.rawCheck f11643 t11643 c11643.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11643 : StrictCut c11643 := physical c11643 f11643 t11643 check11643
theorem check11649 : FifthStrict.CornerKernel.rawCheck f11649 t11649 c11649.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11649 : StrictCut c11649 := physical c11649 f11649 t11649 check11649
theorem check11654 : FifthStrict.CornerKernel.rawCheck f11654 t11654 c11654.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11654 : StrictCut c11654 := physical c11654 f11654 t11654 check11654
theorem check11661 : FifthStrict.CornerKernel.rawCheck f11661 t11661 c11661.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11661 : StrictCut c11661 := physical c11661 f11661 t11661 check11661
theorem check11666 : FifthStrict.CornerKernel.rawCheck f11666 t11666 c11666.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11666 : StrictCut c11666 := physical c11666 f11666 t11666 check11666
theorem check11670 : FifthStrict.CornerKernel.rawCheck f11670 t11670 c11670.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11670 : StrictCut c11670 := physical c11670 f11670 t11670 check11670
theorem check11705 : FifthStrict.CornerKernel.rawCheck f11705 t11705 c11705.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11705 : StrictCut c11705 := physical c11705 f11705 t11705 check11705
theorem check11740 : FifthStrict.CornerKernel.rawCheck f11740 t11740 c11740.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11740 : StrictCut c11740 := physical c11740 f11740 t11740 check11740
theorem check11742 : FifthStrict.CornerKernel.rawCheck f11742 t11742 c11742.box = true := check_of_batch batchCheckOK 8 rfl
theorem area11742 : StrictCut c11742 := physical c11742 f11742 t11742 check11742
theorem check11743 : FifthStrict.CornerKernel.rawCheck f11743 t11743 c11743.box = true := check_of_batch batchCheckOK 9 rfl
theorem area11743 : StrictCut c11743 := physical c11743 f11743 t11743 check11743
theorem check11745 : FifthStrict.CornerKernel.rawCheck f11745 t11745 c11745.box = true := check_of_batch batchCheckOK 10 rfl
theorem area11745 : StrictCut c11745 := physical c11745 f11745 t11745 check11745
theorem check11760 : FifthStrict.CornerKernel.rawCheck f11760 t11760 c11760.box = true := check_of_batch batchCheckOK 11 rfl
theorem area11760 : StrictCut c11760 := physical c11760 f11760 t11760 check11760
theorem check11766 : FifthStrict.CornerKernel.rawCheck f11766 t11766 c11766.box = true := check_of_batch batchCheckOK 12 rfl
theorem area11766 : StrictCut c11766 := physical c11766 f11766 t11766 check11766
theorem check11768 : FifthStrict.CornerKernel.rawCheck f11768 t11768 c11768.box = true := check_of_batch batchCheckOK 13 rfl
theorem area11768 : StrictCut c11768 := physical c11768 f11768 t11768 check11768
theorem check11779 : FifthStrict.CornerKernel.rawCheck f11779 t11779 c11779.box = true := check_of_batch batchCheckOK 14 rfl
theorem area11779 : StrictCut c11779 := physical c11779 f11779 t11779 check11779
theorem check11796 : FifthStrict.CornerKernel.rawCheck f11796 t11796 c11796.box = true := check_of_batch batchCheckOK 15 rfl
theorem area11796 : StrictCut c11796 := physical c11796 f11796 t11796 check11796
theorem check11800 : FifthStrict.CornerKernel.rawCheck f11800 t11800 c11800.box = true := check_of_batch batchCheckOK 16 rfl
theorem area11800 : StrictCut c11800 := physical c11800 f11800 t11800 check11800
theorem check11803 : FifthStrict.CornerKernel.rawCheck f11803 t11803 c11803.box = true := check_of_batch batchCheckOK 17 rfl
theorem area11803 : StrictCut c11803 := physical c11803 f11803 t11803 check11803
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11643
  · exact area11649
  · exact area11654
  · exact area11661
  · exact area11666
  · exact area11670
  · exact area11705
  · exact area11740
  · exact area11742
  · exact area11743
  · exact area11745
  · exact area11760
  · exact area11766
  · exact area11768
  · exact area11779
  · exact area11796
  · exact area11800
  · exact area11803
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0468
