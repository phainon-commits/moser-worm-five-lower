import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0453
def c9029 : Cut := ⟨9029,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-8610882487532389,-7534522176590841),(-12918559768513574,-12238635570170754),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f9029 : AnnotatedLeaf := [⟨⟨17688227414480472,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨7154482203914605,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨32922801160414813,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨14292083259118044,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t9029 : CornerProof.Search := .done
def c9034 : Cut := ⟨9034,[(71331897332953441,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f9034 : AnnotatedLeaf := [⟨⟨48651550474047064,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16615466325991751,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4550751018432372,[6, 2, 10, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨2239826219456747,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t9034 : CornerProof.Search := .done
def c9050 : Cut := ⟨9050,[(71921417145622478,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f9050 : AnnotatedLeaf := [⟨⟨15891113126533004,[6, 2, 7, 1, 11, 5, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨158867611360834,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨25596442669340837,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨30411170630693259,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.rotate 8 .terminal)⟩]
def t9050 : CornerProof.Search := .done
def c9052 : Cut := ⟨9052,[(71921417145622478,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f9052 : AnnotatedLeaf := [⟨⟨5501571219946756,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31919383920149532,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨14444230721493391,[6, 2, 7, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20192408176338256,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9052 : CornerProof.Search := .done
def c9099 : Cut := ⟨9099,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,14148475504056880),(-16318180760227671,-14958332363542032),(6458161865649291,7534522176590839),(-16318180760227671,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f9099 : AnnotatedLeaf := [⟨⟨12583111474126288,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6447107077802368,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨38753936610643307,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨14273438875355972,[0, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t9099 : CornerProof.Search := .done
def c9121 : Cut := ⟨9121,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def f9121 : AnnotatedLeaf := [⟨⟨1845006088476311,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44767394890572338,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3673999394290327,[0, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21771193664588959,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t9121 : CornerProof.Search := .done
def c9130 : Cut := ⟨9130,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,6799241983428195),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f9130 : AnnotatedLeaf := [⟨⟨26046567698274755,[0, 9, 8, 5, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨24062215699683528,[0, 9, 8, 2, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15302191078902440,[0, 8, 5, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6646619561067211,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t9130 : CornerProof.Search := .done
def c9148 : Cut := ⟨9148,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9148 : AnnotatedLeaf := [⟨⟨27441239862852033,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5347467192012580,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3288694468602599,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35980192514460722,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t9148 : CornerProof.Search := .done
def c9174 : Cut := ⟨9174,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f9174 : AnnotatedLeaf := [⟨⟨3588366297239207,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2192239818891904,[0, 2, 8, 3, 10, 1, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨34737464584277960,[0, 2, 8, 5, 10, 1, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨31539523337518863,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t9174 : CornerProof.Search := .done
def c9175 : Cut := ⟨9175,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f9175 : AnnotatedLeaf := [⟨⟨3588366297239207,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2192239818891904,[0, 2, 8, 3, 10, 1, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨34737464584277960,[0, 2, 8, 5, 10, 1, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨31539523337518863,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩]
def t9175 : CornerProof.Search := .done
def c9186 : Cut := ⟨9186,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-2719696793371279,0),(0,2152720621883097)]⟩
def f9186 : AnnotatedLeaf := [⟨⟨3588366297239207,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2192239818891904,[0, 2, 8, 3, 10, 1, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨34737464584277960,[0, 2, 8, 5, 10, 1, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨31539523337518863,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩]
def t9186 : CornerProof.Search := .done
def c9221 : Cut := ⟨9221,[(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9221 : AnnotatedLeaf := [⟨⟨23444946305980444,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨24801888295639360,[0, 9, 2, 8, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5020488565242913,[0, 2, 8, 10, 11, 3, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18790270871065216,[0, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t9221 : CornerProof.Search := .done
def c9230 : Cut := ⟨9230,[(66026219018932111,70742377520284405),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9230 : AnnotatedLeaf := [⟨⟨1239513619765383,[0, 9, 7, 2, 8, 10, 1, 3, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5569307375955041,[0, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨38817086516963860,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26431686525243650,[0, 9, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9230 : CornerProof.Search := .done
def c9231 : Cut := ⟨9231,[(66026219018932111,70742377520284405),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4504013958536214),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9231 : AnnotatedLeaf := [⟨⟨19212888660097664,[8, 1, 3, 4, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨15472920034062455,[0, 8, 1, 3, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18040819218969524,[0, 9, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨19330966124798291,[0, 2, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t9231 : CornerProof.Search := .done
def c9232 : Cut := ⟨9232,[(66026219018932111,70742377520284405),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9232 : AnnotatedLeaf := [⟨⟨2916417772089711,[0, 9, 2, 8, 10, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22914801148705651,[0, 9, 2, 8, 10, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29651168017448157,[0, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16575207099684415,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9232 : CornerProof.Search := .done
def c9233 : Cut := ⟨9233,[(66026219018932111,70742377520284405),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4593650002639694),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9233 : AnnotatedLeaf := [⟨⟨29607493981759363,[0, 9, 7, 8, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨3052850179489243,[0, 2, 8, 1, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7772798697733352,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31624451178945976,[0, 8, 1, 3, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t9233 : CornerProof.Search := .done
def c9241 : Cut := ⟨9241,[(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9241 : AnnotatedLeaf := [⟨⟨15725455744258757,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8604003221087181,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18664497367090963,[0, 9, 8, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29063637705491033,[0, 9, 7, 8, 10, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def t9241 : CornerProof.Search := .done
def c9243 : Cut := ⟨9243,[(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9243 : AnnotatedLeaf := [⟨⟨15725455744258757,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8604003221087181,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18664497367090963,[0, 9, 8, 1, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨29063637705491033,[0, 9, 7, 8, 10, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def t9243 : CornerProof.Search := .done
def cuts : List Cut := [c9029,c9034,c9050,c9052,c9099,c9121,c9130,c9148,c9174,c9175,c9186,c9221,c9230,c9231,c9232,c9233,c9241,c9243]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9029,t9029,c9029.box),(f9034,t9034,c9034.box),(f9050,t9050,c9050.box),(f9052,t9052,c9052.box),(f9099,t9099,c9099.box),(f9121,t9121,c9121.box),(f9130,t9130,c9130.box),(f9148,t9148,c9148.box),(f9174,t9174,c9174.box),(f9175,t9175,c9175.box),(f9186,t9186,c9186.box),(f9221,t9221,c9221.box),(f9230,t9230,c9230.box),(f9231,t9231,c9231.box),(f9232,t9232,c9232.box),(f9233,t9233,c9233.box),(f9241,t9241,c9241.box),(f9243,t9243,c9243.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9029 : FifthStrict.CornerKernel.rawCheck f9029 t9029 c9029.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9029 : StrictCut c9029 := physical c9029 f9029 t9029 check9029
theorem check9034 : FifthStrict.CornerKernel.rawCheck f9034 t9034 c9034.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9034 : StrictCut c9034 := physical c9034 f9034 t9034 check9034
theorem check9050 : FifthStrict.CornerKernel.rawCheck f9050 t9050 c9050.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9050 : StrictCut c9050 := physical c9050 f9050 t9050 check9050
theorem check9052 : FifthStrict.CornerKernel.rawCheck f9052 t9052 c9052.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9052 : StrictCut c9052 := physical c9052 f9052 t9052 check9052
theorem check9099 : FifthStrict.CornerKernel.rawCheck f9099 t9099 c9099.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9099 : StrictCut c9099 := physical c9099 f9099 t9099 check9099
theorem check9121 : FifthStrict.CornerKernel.rawCheck f9121 t9121 c9121.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9121 : StrictCut c9121 := physical c9121 f9121 t9121 check9121
theorem check9130 : FifthStrict.CornerKernel.rawCheck f9130 t9130 c9130.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9130 : StrictCut c9130 := physical c9130 f9130 t9130 check9130
theorem check9148 : FifthStrict.CornerKernel.rawCheck f9148 t9148 c9148.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9148 : StrictCut c9148 := physical c9148 f9148 t9148 check9148
theorem check9174 : FifthStrict.CornerKernel.rawCheck f9174 t9174 c9174.box = true := check_of_batch batchCheckOK 8 rfl
theorem area9174 : StrictCut c9174 := physical c9174 f9174 t9174 check9174
theorem check9175 : FifthStrict.CornerKernel.rawCheck f9175 t9175 c9175.box = true := check_of_batch batchCheckOK 9 rfl
theorem area9175 : StrictCut c9175 := physical c9175 f9175 t9175 check9175
theorem check9186 : FifthStrict.CornerKernel.rawCheck f9186 t9186 c9186.box = true := check_of_batch batchCheckOK 10 rfl
theorem area9186 : StrictCut c9186 := physical c9186 f9186 t9186 check9186
theorem check9221 : FifthStrict.CornerKernel.rawCheck f9221 t9221 c9221.box = true := check_of_batch batchCheckOK 11 rfl
theorem area9221 : StrictCut c9221 := physical c9221 f9221 t9221 check9221
theorem check9230 : FifthStrict.CornerKernel.rawCheck f9230 t9230 c9230.box = true := check_of_batch batchCheckOK 12 rfl
theorem area9230 : StrictCut c9230 := physical c9230 f9230 t9230 check9230
theorem check9231 : FifthStrict.CornerKernel.rawCheck f9231 t9231 c9231.box = true := check_of_batch batchCheckOK 13 rfl
theorem area9231 : StrictCut c9231 := physical c9231 f9231 t9231 check9231
theorem check9232 : FifthStrict.CornerKernel.rawCheck f9232 t9232 c9232.box = true := check_of_batch batchCheckOK 14 rfl
theorem area9232 : StrictCut c9232 := physical c9232 f9232 t9232 check9232
theorem check9233 : FifthStrict.CornerKernel.rawCheck f9233 t9233 c9233.box = true := check_of_batch batchCheckOK 15 rfl
theorem area9233 : StrictCut c9233 := physical c9233 f9233 t9233 check9233
theorem check9241 : FifthStrict.CornerKernel.rawCheck f9241 t9241 c9241.box = true := check_of_batch batchCheckOK 16 rfl
theorem area9241 : StrictCut c9241 := physical c9241 f9241 t9241 check9241
theorem check9243 : FifthStrict.CornerKernel.rawCheck f9243 t9243 c9243.box = true := check_of_batch batchCheckOK 17 rfl
theorem area9243 : StrictCut c9243 := physical c9243 f9243 t9243 check9243
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9029
  · exact area9034
  · exact area9050
  · exact area9052
  · exact area9099
  · exact area9121
  · exact area9130
  · exact area9148
  · exact area9174
  · exact area9175
  · exact area9186
  · exact area9221
  · exact area9230
  · exact area9231
  · exact area9232
  · exact area9233
  · exact area9241
  · exact area9243
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0453
