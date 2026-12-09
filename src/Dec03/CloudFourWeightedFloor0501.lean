import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0501
def c18789 : Cut := ⟨18789,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f18789 : AnnotatedLeaf := [⟨⟨13051033012400852,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8052875316721232,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8556583839276494,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨42397101869529356,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18789 : CornerProof.Search := .done
def c18791 : Cut := ⟨18791,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f18791 : AnnotatedLeaf := [⟨⟨13051033012400852,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8052875316721232,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8556583839276494,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨42397101869529356,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18791 : CornerProof.Search := .done
def c18814 : Cut := ⟨18814,[(68384298269608258,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(0,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f18814 : AnnotatedLeaf := [⟨⟨10092647623650439,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨27921904251144389,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2125650387368548,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31917391775764557,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t18814 : CornerProof.Search := .done
def c18817 : Cut := ⟨18817,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,0),(-8610882487532389,-7534522176590841),(-10878787173485114,0),(-8610882487532389,-5249879232119044),(-1359848396685640,0),(0,1076360310941548)]⟩
def f18817 : AnnotatedLeaf := [⟨⟨9140210592888595,[0, 6, 2, 1, 11, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29462283403601226,[0, 6, 2, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16360347799755102,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17094752241683011,[0, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t18817 : CornerProof.Search := .done
def c18830 : Cut := ⟨18830,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,1699810495857048),(-6458161865649292,-5381801554707744),(-3059658892542689,-2889677842956984),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f18830 : AnnotatedLeaf := [⟨⟨27414354138295811,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15636464311755076,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3490116913611514,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25516658674265533,[0, 9, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18830 : CornerProof.Search := .done
def c18831 : Cut := ⟨18831,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,1699810495857048),(-6458161865649292,-5381801554707744),(-2889677842956984,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f18831 : AnnotatedLeaf := [⟨⟨15702495729137580,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27745852865550385,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3440867998094036,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25168377445145933,[0, 9, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18831 : CornerProof.Search := .done
def c18860 : Cut := ⟨18860,[(73100456770960552,73689976583629588),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f18860 : AnnotatedLeaf := [⟨⟨18452151221960714,[2, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21768306338564165,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27503662879667594,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4333473597735460,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18860 : CornerProof.Search := .done
def c18867 : Cut := ⟨18867,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f18867 : AnnotatedLeaf := [⟨⟨15094149939520434,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27602007632967648,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20606179094262696,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8755257371177156,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t18867 : CornerProof.Search := .done
def c18875 : Cut := ⟨18875,[(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10685852965448562),(10878787173485113,16318180760227669),(8997312232263047,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]⟩
def f18875 : AnnotatedLeaf := [⟨⟨8334528211684443,[0, 9, 6, 10, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨19945853750850260,[6, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨33122817509946590,[6, 3, 11, 8, 5, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10654394565446640,[0, 2, 10, 3, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t18875 : CornerProof.Search := .done
def c18878 : Cut := ⟨18878,[(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10125105092101049),(5439393586742556,10878787173485113),(9659151145438250,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]⟩
def f18878 : AnnotatedLeaf := [⟨⟨8334528211684443,[0, 9, 6, 10, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨19945853750850260,[6, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨33122817509946590,[6, 3, 11, 8, 5, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10654394565446640,[0, 2, 10, 3, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t18878 : CornerProof.Search := .done
def c18879 : Cut := ⟨18879,[(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10125105092101049),(10878787173485113,16318180760227669),(9763742022608362,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]⟩
def f18879 : AnnotatedLeaf := [⟨⟨28292835027993933,[4, 0, 6, 3, 11]⟩,.terminal⟩,⟨⟨10905814607914453,[0, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨2342749755958416,[4, 0, 9, 6, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30516194646061133,[0, 2, 6, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t18879 : CornerProof.Search := .done
def c18900 : Cut := ⟨18900,[(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-7534522176590841,-6996342021120067),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f18900 : AnnotatedLeaf := [⟨⟨2656043348583587,[11, 2, 7, 1, 8, 10]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18973942507733757,[4, 5, 2, 1, 8]⟩,.terminal⟩,⟨⟨20496346603587077,[6, 7, 12, 1, 8, 4, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29931261578023512,[11, 6, 7, 1, 8, 10]⟩,(.rotate 1 .terminal)⟩]
def t18900 : CornerProof.Search := .done
def c18901 : Cut := ⟨18901,[(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6996342021120067,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f18901 : AnnotatedLeaf := [⟨⟨2656043348583587,[11, 2, 7, 1, 8, 10]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18973942507733757,[4, 5, 2, 1, 8]⟩,.terminal⟩,⟨⟨20496346603587077,[6, 7, 12, 1, 8, 4, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29931261578023512,[11, 6, 7, 1, 8, 10]⟩,(.rotate 1 .terminal)⟩]
def t18901 : CornerProof.Search := .done
def c18908 : Cut := ⟨18908,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f18908 : AnnotatedLeaf := [⟨⟨21631028241472698,[0, 6, 2, 7, 10, 11, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17186709315853294,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4183563461556007,[0, 9, 2, 7, 10, 11, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29056293019045935,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t18908 : CornerProof.Search := .done
def c18917 : Cut := ⟨18917,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18917 : AnnotatedLeaf := [⟨⟨7517536320661118,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38245224442066713,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨2072379933280535,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24222453341919568,[0, 9, 6, 2, 10, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩]
def t18917 : CornerProof.Search := .done
def c18920 : Cut := ⟨18920,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18920 : AnnotatedLeaf := [⟨⟨7517536320661118,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38245224442066713,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨2072379933280535,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24222453341919568,[0, 9, 6, 2, 10, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩]
def t18920 : CornerProof.Search := .done
def c18945 : Cut := ⟨18945,[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8940453025959599,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f18945 : AnnotatedLeaf := [⟨⟨30786027781706239,[4, 8, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7128180612784491,[9, 5, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30269366617888576,[2, 10, 1, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3874019025548628,[2, 1, 6, 4, 7, 8]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t18945 : CornerProof.Search := .done
def c18952 : Cut := ⟨18952,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f18952 : AnnotatedLeaf := [⟨⟨30224364416626474,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13383217957505981,[0, 8, 2, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨26639141851688320,[0, 9, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨1810869812107159,[0, 9, 8, 5, 10, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t18952 : CornerProof.Search := .done
def cuts : List Cut := [c18789,c18791,c18814,c18817,c18830,c18831,c18860,c18867,c18875,c18878,c18879,c18900,c18901,c18908,c18917,c18920,c18945,c18952]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18789,t18789,c18789.box),(f18791,t18791,c18791.box),(f18814,t18814,c18814.box),(f18817,t18817,c18817.box),(f18830,t18830,c18830.box),(f18831,t18831,c18831.box),(f18860,t18860,c18860.box),(f18867,t18867,c18867.box),(f18875,t18875,c18875.box),(f18878,t18878,c18878.box),(f18879,t18879,c18879.box),(f18900,t18900,c18900.box),(f18901,t18901,c18901.box),(f18908,t18908,c18908.box),(f18917,t18917,c18917.box),(f18920,t18920,c18920.box),(f18945,t18945,c18945.box),(f18952,t18952,c18952.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18789 : FifthStrict.CornerKernel.rawCheck f18789 t18789 c18789.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18789 : StrictCut c18789 := physical c18789 f18789 t18789 check18789
theorem check18791 : FifthStrict.CornerKernel.rawCheck f18791 t18791 c18791.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18791 : StrictCut c18791 := physical c18791 f18791 t18791 check18791
theorem check18814 : FifthStrict.CornerKernel.rawCheck f18814 t18814 c18814.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18814 : StrictCut c18814 := physical c18814 f18814 t18814 check18814
theorem check18817 : FifthStrict.CornerKernel.rawCheck f18817 t18817 c18817.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18817 : StrictCut c18817 := physical c18817 f18817 t18817 check18817
theorem check18830 : FifthStrict.CornerKernel.rawCheck f18830 t18830 c18830.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18830 : StrictCut c18830 := physical c18830 f18830 t18830 check18830
theorem check18831 : FifthStrict.CornerKernel.rawCheck f18831 t18831 c18831.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18831 : StrictCut c18831 := physical c18831 f18831 t18831 check18831
theorem check18860 : FifthStrict.CornerKernel.rawCheck f18860 t18860 c18860.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18860 : StrictCut c18860 := physical c18860 f18860 t18860 check18860
theorem check18867 : FifthStrict.CornerKernel.rawCheck f18867 t18867 c18867.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18867 : StrictCut c18867 := physical c18867 f18867 t18867 check18867
theorem check18875 : FifthStrict.CornerKernel.rawCheck f18875 t18875 c18875.box = true := check_of_batch batchCheckOK 8 rfl
theorem area18875 : StrictCut c18875 := physical c18875 f18875 t18875 check18875
theorem check18878 : FifthStrict.CornerKernel.rawCheck f18878 t18878 c18878.box = true := check_of_batch batchCheckOK 9 rfl
theorem area18878 : StrictCut c18878 := physical c18878 f18878 t18878 check18878
theorem check18879 : FifthStrict.CornerKernel.rawCheck f18879 t18879 c18879.box = true := check_of_batch batchCheckOK 10 rfl
theorem area18879 : StrictCut c18879 := physical c18879 f18879 t18879 check18879
theorem check18900 : FifthStrict.CornerKernel.rawCheck f18900 t18900 c18900.box = true := check_of_batch batchCheckOK 11 rfl
theorem area18900 : StrictCut c18900 := physical c18900 f18900 t18900 check18900
theorem check18901 : FifthStrict.CornerKernel.rawCheck f18901 t18901 c18901.box = true := check_of_batch batchCheckOK 12 rfl
theorem area18901 : StrictCut c18901 := physical c18901 f18901 t18901 check18901
theorem check18908 : FifthStrict.CornerKernel.rawCheck f18908 t18908 c18908.box = true := check_of_batch batchCheckOK 13 rfl
theorem area18908 : StrictCut c18908 := physical c18908 f18908 t18908 check18908
theorem check18917 : FifthStrict.CornerKernel.rawCheck f18917 t18917 c18917.box = true := check_of_batch batchCheckOK 14 rfl
theorem area18917 : StrictCut c18917 := physical c18917 f18917 t18917 check18917
theorem check18920 : FifthStrict.CornerKernel.rawCheck f18920 t18920 c18920.box = true := check_of_batch batchCheckOK 15 rfl
theorem area18920 : StrictCut c18920 := physical c18920 f18920 t18920 check18920
theorem check18945 : FifthStrict.CornerKernel.rawCheck f18945 t18945 c18945.box = true := check_of_batch batchCheckOK 16 rfl
theorem area18945 : StrictCut c18945 := physical c18945 f18945 t18945 check18945
theorem check18952 : FifthStrict.CornerKernel.rawCheck f18952 t18952 c18952.box = true := check_of_batch batchCheckOK 17 rfl
theorem area18952 : StrictCut c18952 := physical c18952 f18952 t18952 check18952
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18789
  · exact area18791
  · exact area18814
  · exact area18817
  · exact area18830
  · exact area18831
  · exact area18860
  · exact area18867
  · exact area18875
  · exact area18878
  · exact area18879
  · exact area18900
  · exact area18901
  · exact area18908
  · exact area18917
  · exact area18920
  · exact area18945
  · exact area18952
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0501
