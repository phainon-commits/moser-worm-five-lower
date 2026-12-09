import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0663
def c25933 : Cut := ⟨25933,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f25933 : AnnotatedLeaf := [⟨⟨5077128351095387,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17735856691458379,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨29165199828703343,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7769120510076565,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12310288656594259,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t25933 : CornerProof.Search := .done
def c25950 : Cut := ⟨25950,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f25950 : AnnotatedLeaf := [⟨⟨6000180947651602,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16968763988983772,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4475230480540169,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31320442495542968,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13292976125209423,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t25950 : CornerProof.Search := .done
def c25980 : Cut := ⟨25980,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,14148475504056880),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f25980 : AnnotatedLeaf := [⟨⟨17829576023149487,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31657494670244048,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨819055396007197,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1873062863763420,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19878405084763781,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t25980 : CornerProof.Search := .done
def c25989 : Cut := ⟨25989,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f25989 : AnnotatedLeaf := [⟨⟨11379047020093,[0, 6, 2, 7, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨15595482363416003,[0, 6, 2, 7, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨486448063155906,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨43406645377644457,[0, 6, 2, 7, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨12557639186691474,[0, 6, 2, 7, 1, 4]⟩,(.rotate 1 .terminal)⟩]
def t25989 : CornerProof.Search := .done
def c25993 : Cut := ⟨25993,[(66026219018932111,75458536021636699),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f25993 : AnnotatedLeaf := [⟨⟨3057015973115764,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16981158111331077,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11795096327083753,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9246681011201382,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30977642615195957,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t25993 : CornerProof.Search := .done
def c26035 : Cut := ⟨26035,[(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-679924198342820,0),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f26035 : AnnotatedLeaf := [⟨⟨18504742942920303,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨11387259568201118,[0, 9, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨19651861649479276,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17333870810774698,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5179859066552539,[0, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t26035 : CornerProof.Search := .done
def c26063 : Cut := ⟨26063,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26063 : AnnotatedLeaf := [⟨⟨9831442654222787,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10336698830286503,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨36737971646526596,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9173042761780638,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5978438145111409,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t26063 : CornerProof.Search := .done
def c26071 : Cut := ⟨26071,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(4079545190056917,4759469388399736),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f26071 : AnnotatedLeaf := [⟨⟨18484967366269973,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13818119390775954,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨8385392001605762,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17550315880986035,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13818799398290210,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t26071 : CornerProof.Search := .done
def c26078 : Cut := ⟨26078,[(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,7074237752028440),(0,679924198342819),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f26078 : AnnotatedLeaf := [⟨⟨10773802407958385,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3498427600655546,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16823777446833254,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨23056247781789005,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17905338800691744,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t26078 : CornerProof.Search := .done
def c26094 : Cut := ⟨26094,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-2152720621883098,0)]⟩
def f26094 : AnnotatedLeaf := [⟨⟨11700839866292127,[0, 6, 2, 7, 10, 11, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2456822040952810,[0, 6, 2, 10, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨13570509970301259,[2, 7, 10, 11, 5, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨17096705400635545,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨27232716759746192,[0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t26094 : CornerProof.Search := .done
def c26106 : Cut := ⟨26106,[(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,10611356628042660),(16318180760227669,19037877553598947),(-10214306628912481,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f26106 : AnnotatedLeaf := [⟨⟨8357107458776228,[2, 7, 10, 11, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨5398377539525039,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9051947525041703,[0, 6, 2, 7, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42577929363300728,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6672232151284236,[0, 6, 2, 7, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t26106 : CornerProof.Search := .done
def c26110 : Cut := ⟨26110,[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(0,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f26110 : AnnotatedLeaf := [⟨⟨224200718665549,[0, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3046502409857660,[0, 2, 7, 11, 12]⟩,.terminal⟩,⟨⟨19271835230785203,[0, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5410124440562696,[0, 9, 6, 2, 7, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44104931238056826,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t26110 : CornerProof.Search := .done
def c26116 : Cut := ⟨26116,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,5439393586742556),(-4305441243766195,-1076360310941549)]⟩
def f26116 : AnnotatedLeaf := [⟨⟨978712255014584,[6, 2, 10, 11, 5, 0]⟩,.terminal⟩,⟨⟨29231036575697989,[0, 9, 6, 2, 1, 3, 8, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12098903465396238,[6, 2, 7, 10, 11, 4, 5, 0]⟩,.terminal⟩,⟨⟨17699248425004018,[0, 6, 2, 1, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12049693316815104,[0, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t26116 : CornerProof.Search := .done
def c26119 : Cut := ⟨26119,[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,10611356628042660),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f26119 : AnnotatedLeaf := [⟨⟨708824787234749,[0, 2, 7, 1, 3, 8, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨6851740941835870,[0, 2, 7, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32495997762344288,[0, 9, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15083931292910796,[0, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16917099253602230,[0, 6, 2, 7, 10, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t26119 : CornerProof.Search := .done
def c26148 : Cut := ⟨26148,[(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-15835581509342111,-12916323731298583),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f26148 : AnnotatedLeaf := [⟨⟨11092871726523677,[4, 5, 10, 1, 11, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8479829900103728,[4, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7994749490082661,[4, 8, 5, 10, 1, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13180958920340168,[4, 9, 5, 10, 1, 11, 7, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31309184000877700,[4, 9, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26148 : CornerProof.Search := .done
def c26181 : Cut := ⟨26181,[(56593902016227524,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f26181 : AnnotatedLeaf := [⟨⟨7961774854186994,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10852775751131707,[0, 9, 8, 2, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨29904345256404179,[5, 10, 11, 7, 12, 0, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨5232496562536493,[0, 9, 5, 1, 7]⟩,.terminal⟩,⟨⟨18106201613668561,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t26181 : CornerProof.Search := .done
def c26194 : Cut := ⟨26194,[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5719856154256980,-4305441243766195),(-679924198342820,-169981049585705),(-6996342021120067,-6727251943384680),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26194 : AnnotatedLeaf := [⟨⟨11125904391034353,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15610579397336830,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16558726984584642,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8102206041914479,[0, 9, 5, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20660177223057629,[0, 5, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t26194 : CornerProof.Search := .done
def c26221 : Cut := ⟨26221,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8228144973920233,-4305441243766195),(0,679924198342819),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26221 : AnnotatedLeaf := [⟨⟨10407444111421813,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16651913273228917,[0, 9, 8, 5, 1, 11, 7, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27367451733635690,[0, 9, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7171799524413846,[0, 9, 2, 1, 11, 3, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10458985395227668,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t26221 : CornerProof.Search := .done
def cuts : List Cut := [c25933,c25950,c25980,c25989,c25993,c26035,c26063,c26071,c26078,c26094,c26106,c26110,c26116,c26119,c26148,c26181,c26194,c26221]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25933,t25933,c25933.box),(f25950,t25950,c25950.box),(f25980,t25980,c25980.box),(f25989,t25989,c25989.box),(f25993,t25993,c25993.box),(f26035,t26035,c26035.box),(f26063,t26063,c26063.box),(f26071,t26071,c26071.box),(f26078,t26078,c26078.box),(f26094,t26094,c26094.box),(f26106,t26106,c26106.box),(f26110,t26110,c26110.box),(f26116,t26116,c26116.box),(f26119,t26119,c26119.box),(f26148,t26148,c26148.box),(f26181,t26181,c26181.box),(f26194,t26194,c26194.box),(f26221,t26221,c26221.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25933 : FifthStrict.CornerKernel.rawCheck f25933 t25933 c25933.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25933 : StrictCut c25933 := physical c25933 f25933 t25933 check25933
theorem check25950 : FifthStrict.CornerKernel.rawCheck f25950 t25950 c25950.box = true := check_of_batch batchCheckOK 1 rfl
theorem area25950 : StrictCut c25950 := physical c25950 f25950 t25950 check25950
theorem check25980 : FifthStrict.CornerKernel.rawCheck f25980 t25980 c25980.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25980 : StrictCut c25980 := physical c25980 f25980 t25980 check25980
theorem check25989 : FifthStrict.CornerKernel.rawCheck f25989 t25989 c25989.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25989 : StrictCut c25989 := physical c25989 f25989 t25989 check25989
theorem check25993 : FifthStrict.CornerKernel.rawCheck f25993 t25993 c25993.box = true := check_of_batch batchCheckOK 4 rfl
theorem area25993 : StrictCut c25993 := physical c25993 f25993 t25993 check25993
theorem check26035 : FifthStrict.CornerKernel.rawCheck f26035 t26035 c26035.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26035 : StrictCut c26035 := physical c26035 f26035 t26035 check26035
theorem check26063 : FifthStrict.CornerKernel.rawCheck f26063 t26063 c26063.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26063 : StrictCut c26063 := physical c26063 f26063 t26063 check26063
theorem check26071 : FifthStrict.CornerKernel.rawCheck f26071 t26071 c26071.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26071 : StrictCut c26071 := physical c26071 f26071 t26071 check26071
theorem check26078 : FifthStrict.CornerKernel.rawCheck f26078 t26078 c26078.box = true := check_of_batch batchCheckOK 8 rfl
theorem area26078 : StrictCut c26078 := physical c26078 f26078 t26078 check26078
theorem check26094 : FifthStrict.CornerKernel.rawCheck f26094 t26094 c26094.box = true := check_of_batch batchCheckOK 9 rfl
theorem area26094 : StrictCut c26094 := physical c26094 f26094 t26094 check26094
theorem check26106 : FifthStrict.CornerKernel.rawCheck f26106 t26106 c26106.box = true := check_of_batch batchCheckOK 10 rfl
theorem area26106 : StrictCut c26106 := physical c26106 f26106 t26106 check26106
theorem check26110 : FifthStrict.CornerKernel.rawCheck f26110 t26110 c26110.box = true := check_of_batch batchCheckOK 11 rfl
theorem area26110 : StrictCut c26110 := physical c26110 f26110 t26110 check26110
theorem check26116 : FifthStrict.CornerKernel.rawCheck f26116 t26116 c26116.box = true := check_of_batch batchCheckOK 12 rfl
theorem area26116 : StrictCut c26116 := physical c26116 f26116 t26116 check26116
theorem check26119 : FifthStrict.CornerKernel.rawCheck f26119 t26119 c26119.box = true := check_of_batch batchCheckOK 13 rfl
theorem area26119 : StrictCut c26119 := physical c26119 f26119 t26119 check26119
theorem check26148 : FifthStrict.CornerKernel.rawCheck f26148 t26148 c26148.box = true := check_of_batch batchCheckOK 14 rfl
theorem area26148 : StrictCut c26148 := physical c26148 f26148 t26148 check26148
theorem check26181 : FifthStrict.CornerKernel.rawCheck f26181 t26181 c26181.box = true := check_of_batch batchCheckOK 15 rfl
theorem area26181 : StrictCut c26181 := physical c26181 f26181 t26181 check26181
theorem check26194 : FifthStrict.CornerKernel.rawCheck f26194 t26194 c26194.box = true := check_of_batch batchCheckOK 16 rfl
theorem area26194 : StrictCut c26194 := physical c26194 f26194 t26194 check26194
theorem check26221 : FifthStrict.CornerKernel.rawCheck f26221 t26221 c26221.box = true := check_of_batch batchCheckOK 17 rfl
theorem area26221 : StrictCut c26221 := physical c26221 f26221 t26221 check26221
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25933
  · exact area25950
  · exact area25980
  · exact area25989
  · exact area25993
  · exact area26035
  · exact area26063
  · exact area26071
  · exact area26078
  · exact area26094
  · exact area26106
  · exact area26110
  · exact area26116
  · exact area26119
  · exact area26148
  · exact area26181
  · exact area26194
  · exact area26221
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0663
