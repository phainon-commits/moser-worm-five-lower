import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0550
def c30082 : Cut := ⟨30082,[(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]⟩
def f30082 : AnnotatedLeaf := [⟨⟨11032349544484905,[9, 2, 6, 10, 1, 4, 12, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35349222426053021,[9, 6, 10, 1, 11, 7, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨24298794712087910,[9, 2, 6, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1377227355302097,[4, 12, 0, 9, 6, 1, 11]⟩,(.rotate 4 .terminal)⟩]
def t30082 : CornerProof.Search := .done
def c30084 : Cut := ⟨30084,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-2719696793371279),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f30084 : AnnotatedLeaf := [⟨⟨736797041545939,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38305380898003373,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19708448333962073,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13306967764416550,[0, 6, 2, 1, 11, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t30084 : CornerProof.Search := .done
def c30085 : Cut := ⟨30085,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f30085 : AnnotatedLeaf := [⟨⟨736797041545939,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38305380898003373,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19708448333962073,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13306967764416550,[0, 6, 2, 1, 11, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t30085 : CornerProof.Search := .done
def c30087 : Cut := ⟨30087,[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-13598483966856393),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f30087 : AnnotatedLeaf := [⟨⟨35122606553008103,[9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9178539891514604,[9, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11508736349900484,[9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16247711243504743,[4, 9, 6, 2, 10, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t30087 : CornerProof.Search := .done
def c30088 : Cut := ⟨30088,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-10878787173485114),(0,538180155470774),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f30088 : AnnotatedLeaf := [⟨⟨28373573644931966,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5204049382535873,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨19347936860463664,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨19132034149996432,[4, 0, 2, 7, 10, 1, 8]⟩,.terminal⟩]
def t30088 : CornerProof.Search := .done
def c30089 : Cut := ⟨30089,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f30089 : AnnotatedLeaf := [⟨⟨28373573644931966,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5204049382535873,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨19347936860463664,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨19132034149996432,[4, 0, 2, 7, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def t30089 : CornerProof.Search := .done
def c30090 : Cut := ⟨30090,[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-7881140821191485,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f30090 : AnnotatedLeaf := [⟨⟨28373573644931966,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5204049382535873,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨19347936860463664,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨19132034149996432,[4, 0, 2, 7, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def t30090 : CornerProof.Search := .done
def c30091 : Cut := ⟨30091,[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-7891409028341890,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f30091 : AnnotatedLeaf := [⟨⟨28373573644931966,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5204049382535873,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨19347936860463664,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19132034149996432,[4, 0, 2, 7, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def t30091 : CornerProof.Search := .done
def c30094 : Cut := ⟨30094,[(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-3229080932824647,0)]⟩
def f30094 : AnnotatedLeaf := [⟨⟨7526271949887739,[2, 10, 1, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨1515710163055689,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨38308867803287736,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24706744121696771,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t30094 : CornerProof.Search := .done
def c30097 : Cut := ⟨30097,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f30097 : AnnotatedLeaf := [⟨⟨12906082473688347,[9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22806553204522926,[9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3950826872358318,[9, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32394131487358342,[9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t30097 : CornerProof.Search := .done
def c30108 : Cut := ⟨30108,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f30108 : AnnotatedLeaf := [⟨⟨14634060270667285,[9, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨17347813540223286,[9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13232841121856258,[9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26842879105181105,[9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t30108 : CornerProof.Search := .done
def c30112 : Cut := ⟨30112,[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5919981710178518,-5381801554707744),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f30112 : AnnotatedLeaf := [⟨⟨9487497994879296,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21893144441141906,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24701583692393001,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨15975367909513732,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t30112 : CornerProof.Search := .done
def c30142 : Cut := ⟨30142,[(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30142 : AnnotatedLeaf := [⟨⟨1787151766799199,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨45935209691060508,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18689681352092031,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5645551227976196,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t30142 : CornerProof.Search := .done
def c30143 : Cut := ⟨30143,[(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f30143 : AnnotatedLeaf := [⟨⟨1787151766799199,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨45935209691060508,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18689681352092031,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5645551227976196,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩]
def t30143 : CornerProof.Search := .done
def c30173 : Cut := ⟨30173,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f30173 : AnnotatedLeaf := [⟨⟨5982723770516815,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24577848337466110,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31683942216814066,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9813079713130943,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t30173 : CornerProof.Search := .done
def c30174 : Cut := ⟨30174,[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f30174 : AnnotatedLeaf := [⟨⟨5982723770516815,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24577848337466110,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31683942216814066,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9813079713130943,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t30174 : CornerProof.Search := .done
def c30184 : Cut := ⟨30184,[(66026219018932111,75458536021636699),(339563412097365133,360786125353450453),(0,3537118876014220),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f30184 : AnnotatedLeaf := [⟨⟨30897506428117655,[0, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14846857067808738,[0, 6, 2, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10701189559648405,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15612040982353137,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t30184 : CornerProof.Search := .done
def c30187 : Cut := ⟨30187,[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(-5439393586742557,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30187 : AnnotatedLeaf := [⟨⟨8593796182240318,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨6898657641267049,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25188348495543950,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31376791718876618,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t30187 : CornerProof.Search := .done
def cuts : List Cut := [c30082,c30084,c30085,c30087,c30088,c30089,c30090,c30091,c30094,c30097,c30108,c30112,c30142,c30143,c30173,c30174,c30184,c30187]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30082,t30082,c30082.box),(f30084,t30084,c30084.box),(f30085,t30085,c30085.box),(f30087,t30087,c30087.box),(f30088,t30088,c30088.box),(f30089,t30089,c30089.box),(f30090,t30090,c30090.box),(f30091,t30091,c30091.box),(f30094,t30094,c30094.box),(f30097,t30097,c30097.box),(f30108,t30108,c30108.box),(f30112,t30112,c30112.box),(f30142,t30142,c30142.box),(f30143,t30143,c30143.box),(f30173,t30173,c30173.box),(f30174,t30174,c30174.box),(f30184,t30184,c30184.box),(f30187,t30187,c30187.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30082 : FifthStrict.CornerKernel.rawCheck f30082 t30082 c30082.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30082 : StrictCut c30082 := physical c30082 f30082 t30082 check30082
theorem check30084 : FifthStrict.CornerKernel.rawCheck f30084 t30084 c30084.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30084 : StrictCut c30084 := physical c30084 f30084 t30084 check30084
theorem check30085 : FifthStrict.CornerKernel.rawCheck f30085 t30085 c30085.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30085 : StrictCut c30085 := physical c30085 f30085 t30085 check30085
theorem check30087 : FifthStrict.CornerKernel.rawCheck f30087 t30087 c30087.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30087 : StrictCut c30087 := physical c30087 f30087 t30087 check30087
theorem check30088 : FifthStrict.CornerKernel.rawCheck f30088 t30088 c30088.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30088 : StrictCut c30088 := physical c30088 f30088 t30088 check30088
theorem check30089 : FifthStrict.CornerKernel.rawCheck f30089 t30089 c30089.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30089 : StrictCut c30089 := physical c30089 f30089 t30089 check30089
theorem check30090 : FifthStrict.CornerKernel.rawCheck f30090 t30090 c30090.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30090 : StrictCut c30090 := physical c30090 f30090 t30090 check30090
theorem check30091 : FifthStrict.CornerKernel.rawCheck f30091 t30091 c30091.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30091 : StrictCut c30091 := physical c30091 f30091 t30091 check30091
theorem check30094 : FifthStrict.CornerKernel.rawCheck f30094 t30094 c30094.box = true := check_of_batch batchCheckOK 8 rfl
theorem area30094 : StrictCut c30094 := physical c30094 f30094 t30094 check30094
theorem check30097 : FifthStrict.CornerKernel.rawCheck f30097 t30097 c30097.box = true := check_of_batch batchCheckOK 9 rfl
theorem area30097 : StrictCut c30097 := physical c30097 f30097 t30097 check30097
theorem check30108 : FifthStrict.CornerKernel.rawCheck f30108 t30108 c30108.box = true := check_of_batch batchCheckOK 10 rfl
theorem area30108 : StrictCut c30108 := physical c30108 f30108 t30108 check30108
theorem check30112 : FifthStrict.CornerKernel.rawCheck f30112 t30112 c30112.box = true := check_of_batch batchCheckOK 11 rfl
theorem area30112 : StrictCut c30112 := physical c30112 f30112 t30112 check30112
theorem check30142 : FifthStrict.CornerKernel.rawCheck f30142 t30142 c30142.box = true := check_of_batch batchCheckOK 12 rfl
theorem area30142 : StrictCut c30142 := physical c30142 f30142 t30142 check30142
theorem check30143 : FifthStrict.CornerKernel.rawCheck f30143 t30143 c30143.box = true := check_of_batch batchCheckOK 13 rfl
theorem area30143 : StrictCut c30143 := physical c30143 f30143 t30143 check30143
theorem check30173 : FifthStrict.CornerKernel.rawCheck f30173 t30173 c30173.box = true := check_of_batch batchCheckOK 14 rfl
theorem area30173 : StrictCut c30173 := physical c30173 f30173 t30173 check30173
theorem check30174 : FifthStrict.CornerKernel.rawCheck f30174 t30174 c30174.box = true := check_of_batch batchCheckOK 15 rfl
theorem area30174 : StrictCut c30174 := physical c30174 f30174 t30174 check30174
theorem check30184 : FifthStrict.CornerKernel.rawCheck f30184 t30184 c30184.box = true := check_of_batch batchCheckOK 16 rfl
theorem area30184 : StrictCut c30184 := physical c30184 f30184 t30184 check30184
theorem check30187 : FifthStrict.CornerKernel.rawCheck f30187 t30187 c30187.box = true := check_of_batch batchCheckOK 17 rfl
theorem area30187 : StrictCut c30187 := physical c30187 f30187 t30187 check30187
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30082
  · exact area30084
  · exact area30085
  · exact area30087
  · exact area30088
  · exact area30089
  · exact area30090
  · exact area30091
  · exact area30094
  · exact area30097
  · exact area30108
  · exact area30112
  · exact area30142
  · exact area30143
  · exact area30173
  · exact area30174
  · exact area30184
  · exact area30187
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0550
