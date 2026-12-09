import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0597
def c2776 : Cut := ⟨2776,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-1076360310941549)]⟩
def f2776 : AnnotatedLeaf := [⟨⟨4997157464217779,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨12834201047633641,[0, 6, 2, 10, 1, 3, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28762057694533015,[4, 0, 9, 6, 2, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22730933564707988,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2733244266835510,[0, 9, 6, 2, 1, 11, 3, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2776 : CornerProof.Search := .done
def c2808 : Cut := ⟨2808,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9178976677628066,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f2808 : AnnotatedLeaf := [⟨⟨3271464557847943,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3949154411651544,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24497703911324383,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26498567979630484,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13840703177473579,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t2808 : CornerProof.Search := .done
def c2817 : Cut := ⟨2817,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8593246391391606,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f2817 : AnnotatedLeaf := [⟨⟨493730347724567,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14515826642526318,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30901773102375828,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16415469248760384,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9730794696540836,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t2817 : CornerProof.Search := .done
def c2826 : Cut := ⟨2826,[(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,7074237752028440),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-8879972565267777,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-134504146183077)]⟩
def f2826 : AnnotatedLeaf := [⟨⟨13400787472429872,[0, 6, 2, 10, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10334839239957167,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29515990997451954,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1912480603360,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18804063847485580,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t2826 : CornerProof.Search := .done
def c2839 : Cut := ⟨2839,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f2839 : AnnotatedLeaf := [⟨⟨15096709800645341,[4, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1248555335856223,[4, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19190269079943487,[4, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨546589709587154,[4, 6, 2, 7, 10, 1, 3]⟩,(.rotate 6 .terminal)⟩,⟨⟨35975470111895729,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t2839 : CornerProof.Search := .done
def c2861 : Cut := ⟨2861,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f2861 : AnnotatedLeaf := [⟨⟨19593088541013675,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4261549021944202,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17447285085724445,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18040336234957024,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12715335154288588,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2861 : CornerProof.Search := .done
def c2865 : Cut := ⟨2865,[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,10611356628042660),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]⟩
def f2865 : AnnotatedLeaf := [⟨⟨13389409663778287,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨12201518679654537,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨2166237043423780,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34876891921597917,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9423536729473412,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t2865 : CornerProof.Search := .done
def c2872 : Cut := ⟨2872,[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(1768559438007110,8842797190035550),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f2872 : AnnotatedLeaf := [⟨⟨21964244844064879,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16298889013047566,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12668889207025897,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13006931268891813,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8118639704897779,[0, 9, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t2872 : CornerProof.Search := .done
def c2950 : Cut := ⟨2950,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f2950 : AnnotatedLeaf := [⟨⟨691829572735994,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨5311208248349467,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨9204781979431306,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23819321559623820,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33030452677787346,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2950 : CornerProof.Search := .done
def c2953 : Cut := ⟨2953,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f2953 : AnnotatedLeaf := [⟨⟨691829572735994,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨5311208248349467,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨9204781979431306,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23819321559623820,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33030452677787346,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t2953 : CornerProof.Search := .done
def c3132 : Cut := ⟨3132,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3132 : AnnotatedLeaf := [⟨⟨15661751298356239,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4591549744537820,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23509794273014295,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14482850652019215,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13811648070000363,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3132 : CornerProof.Search := .done
def c3133 : Cut := ⟨3133,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3133 : AnnotatedLeaf := [⟨⟨135168661180126,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨14819232621393561,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨336032663124500,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7033760513863884,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨49733399578365864,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t3133 : CornerProof.Search := .done
def c3193 : Cut := ⟨3193,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f3193 : AnnotatedLeaf := [⟨⟨6413402708238477,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨4149892745152041,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7918820954174194,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12071683913349509,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨41503793717013712,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t3193 : CornerProof.Search := .done
def c3194 : Cut := ⟨3194,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3194 : AnnotatedLeaf := [⟨⟨13059435157089490,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨171982093475737,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨28942399938831091,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17957717285435809,[0, 9, 6, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11926059563095807,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3194 : CornerProof.Search := .done
def c3195 : Cut := ⟨3195,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3195 : AnnotatedLeaf := [⟨⟨25094448828789593,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21154956688031,[0, 2, 7, 10, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10312274764672160,[0, 6, 2, 7, 10, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19451111138044648,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17178604349733502,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t3195 : CornerProof.Search := .done
def c3198 : Cut := ⟨3198,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3198 : AnnotatedLeaf := [⟨⟨9517137372977322,[0, 2, 7, 10, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13528580102246663,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2162404081657884,[0, 2, 7, 10, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16135145896517642,[0, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30714326584528423,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3198 : CornerProof.Search := .done
def c3361 : Cut := ⟨3361,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3361 : AnnotatedLeaf := [⟨⟨10174707584107011,[0, 6, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨10251985534582927,[0, 6, 2, 7, 1, 3, 12]⟩,.terminal⟩,⟨⟨4709223965641437,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨22220807592834126,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨24700869360762433,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩]
def t3361 : CornerProof.Search := .done
def c3410 : Cut := ⟨3410,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3410 : AnnotatedLeaf := [⟨⟨4904375318498166,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨23684182634275542,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4107645453975091,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21744426430131690,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17616964201047446,[6, 2, 7, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t3410 : CornerProof.Search := .done
def cuts : List Cut := [c2776,c2808,c2817,c2826,c2839,c2861,c2865,c2872,c2950,c2953,c3132,c3133,c3193,c3194,c3195,c3198,c3361,c3410]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2776,t2776,c2776.box),(f2808,t2808,c2808.box),(f2817,t2817,c2817.box),(f2826,t2826,c2826.box),(f2839,t2839,c2839.box),(f2861,t2861,c2861.box),(f2865,t2865,c2865.box),(f2872,t2872,c2872.box),(f2950,t2950,c2950.box),(f2953,t2953,c2953.box),(f3132,t3132,c3132.box),(f3133,t3133,c3133.box),(f3193,t3193,c3193.box),(f3194,t3194,c3194.box),(f3195,t3195,c3195.box),(f3198,t3198,c3198.box),(f3361,t3361,c3361.box),(f3410,t3410,c3410.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2776 : FifthStrict.CornerKernel.rawCheck f2776 t2776 c2776.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2776 : StrictCut c2776 := physical c2776 f2776 t2776 check2776
theorem check2808 : FifthStrict.CornerKernel.rawCheck f2808 t2808 c2808.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2808 : StrictCut c2808 := physical c2808 f2808 t2808 check2808
theorem check2817 : FifthStrict.CornerKernel.rawCheck f2817 t2817 c2817.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2817 : StrictCut c2817 := physical c2817 f2817 t2817 check2817
theorem check2826 : FifthStrict.CornerKernel.rawCheck f2826 t2826 c2826.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2826 : StrictCut c2826 := physical c2826 f2826 t2826 check2826
theorem check2839 : FifthStrict.CornerKernel.rawCheck f2839 t2839 c2839.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2839 : StrictCut c2839 := physical c2839 f2839 t2839 check2839
theorem check2861 : FifthStrict.CornerKernel.rawCheck f2861 t2861 c2861.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2861 : StrictCut c2861 := physical c2861 f2861 t2861 check2861
theorem check2865 : FifthStrict.CornerKernel.rawCheck f2865 t2865 c2865.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2865 : StrictCut c2865 := physical c2865 f2865 t2865 check2865
theorem check2872 : FifthStrict.CornerKernel.rawCheck f2872 t2872 c2872.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2872 : StrictCut c2872 := physical c2872 f2872 t2872 check2872
theorem check2950 : FifthStrict.CornerKernel.rawCheck f2950 t2950 c2950.box = true := check_of_batch batchCheckOK 8 rfl
theorem area2950 : StrictCut c2950 := physical c2950 f2950 t2950 check2950
theorem check2953 : FifthStrict.CornerKernel.rawCheck f2953 t2953 c2953.box = true := check_of_batch batchCheckOK 9 rfl
theorem area2953 : StrictCut c2953 := physical c2953 f2953 t2953 check2953
theorem check3132 : FifthStrict.CornerKernel.rawCheck f3132 t3132 c3132.box = true := check_of_batch batchCheckOK 10 rfl
theorem area3132 : StrictCut c3132 := physical c3132 f3132 t3132 check3132
theorem check3133 : FifthStrict.CornerKernel.rawCheck f3133 t3133 c3133.box = true := check_of_batch batchCheckOK 11 rfl
theorem area3133 : StrictCut c3133 := physical c3133 f3133 t3133 check3133
theorem check3193 : FifthStrict.CornerKernel.rawCheck f3193 t3193 c3193.box = true := check_of_batch batchCheckOK 12 rfl
theorem area3193 : StrictCut c3193 := physical c3193 f3193 t3193 check3193
theorem check3194 : FifthStrict.CornerKernel.rawCheck f3194 t3194 c3194.box = true := check_of_batch batchCheckOK 13 rfl
theorem area3194 : StrictCut c3194 := physical c3194 f3194 t3194 check3194
theorem check3195 : FifthStrict.CornerKernel.rawCheck f3195 t3195 c3195.box = true := check_of_batch batchCheckOK 14 rfl
theorem area3195 : StrictCut c3195 := physical c3195 f3195 t3195 check3195
theorem check3198 : FifthStrict.CornerKernel.rawCheck f3198 t3198 c3198.box = true := check_of_batch batchCheckOK 15 rfl
theorem area3198 : StrictCut c3198 := physical c3198 f3198 t3198 check3198
theorem check3361 : FifthStrict.CornerKernel.rawCheck f3361 t3361 c3361.box = true := check_of_batch batchCheckOK 16 rfl
theorem area3361 : StrictCut c3361 := physical c3361 f3361 t3361 check3361
theorem check3410 : FifthStrict.CornerKernel.rawCheck f3410 t3410 c3410.box = true := check_of_batch batchCheckOK 17 rfl
theorem area3410 : StrictCut c3410 := physical c3410 f3410 t3410 check3410
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2776
  · exact area2808
  · exact area2817
  · exact area2826
  · exact area2839
  · exact area2861
  · exact area2865
  · exact area2872
  · exact area2950
  · exact area2953
  · exact area3132
  · exact area3133
  · exact area3193
  · exact area3194
  · exact area3195
  · exact area3198
  · exact area3361
  · exact area3410
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0597
