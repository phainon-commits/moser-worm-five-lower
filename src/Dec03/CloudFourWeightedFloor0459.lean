import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0459
def c9936 : Cut := ⟨9936,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f9936 : AnnotatedLeaf := [⟨⟨33784234958254265,[0, 6, 2, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨228182765427273,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨28440704993179917,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨9604471321066479,[6, 2, 7, 10, 1, 3, 4, 0]⟩,(.rotate 7 .terminal)⟩]
def t9936 : CornerProof.Search := .done
def c9963 : Cut := ⟨9963,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f9963 : AnnotatedLeaf := [⟨⟨857422103341199,[0, 2, 7, 10, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31811235519315409,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨24326157166598090,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15062779248673237,[0, 6, 2, 7, 10, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t9963 : CornerProof.Search := .done
def c9972 : Cut := ⟨9972,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f9972 : AnnotatedLeaf := [⟨⟨12778893830624783,[0, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16399977226330199,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10664609305862269,[0, 6, 2, 7, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨32214113675110683,[0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9972 : CornerProof.Search := .done
def c10009 : Cut := ⟨10009,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10009 : AnnotatedLeaf := [⟨⟨6516839877683850,[7, 12, 0, 2, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨23263518831020621,[4, 7, 0, 2, 5, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨19057392983849834,[7, 12, 0, 2, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨23219842345373629,[4, 7, 12, 9, 2, 8, 5, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩]
def t10009 : CornerProof.Search := .done
def c10029 : Cut := ⟨10029,[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10029 : AnnotatedLeaf := [⟨⟨9519094087424328,[0, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19027738670802102,[0, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31707276739899279,[9, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨11803484539802224,[9, 2, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t10029 : CornerProof.Search := .done
def c10030 : Cut := ⟨10030,[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10030 : AnnotatedLeaf := [⟨⟨9519094087424328,[0, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨19027738670802102,[0, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨31707276739899279,[9, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨11803484539802224,[9, 2, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t10030 : CornerProof.Search := .done
def c10050 : Cut := ⟨10050,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10050 : AnnotatedLeaf := [⟨⟨14392088333238071,[7, 0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨404732373616293,[7, 0, 9, 2, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15922335249684074,[7, 0, 9, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨41338438081389496,[9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t10050 : CornerProof.Search := .done
def c10059 : Cut := ⟨10059,[(0,1179039625338073),(120262041784483484,121146321503487039),(0,10611356628042660),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-1359848396685640),(106625063049802,4305441243766194)]⟩
def f10059 : AnnotatedLeaf := [⟨⟨9486693688014644,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22955781311241337,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12854941685990155,[4, 7, 9, 5, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨26760177352681797,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10059 : CornerProof.Search := .done
def c10064 : Cut := ⟨10064,[(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f10064 : AnnotatedLeaf := [⟨⟨3784080411607782,[0, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨13828948003653311,[7, 12, 0, 2, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23309596708046520,[7, 12, 0, 8, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨31134968914620320,[7, 12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t10064 : CornerProof.Search := .done
def c10068 : Cut := ⟨10068,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f10068 : AnnotatedLeaf := [⟨⟨27645536688777237,[0, 9, 8, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21894348091192716,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨20838484562875256,[7, 0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1679224695082725,[0, 9, 3, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def t10068 : CornerProof.Search := .done
def c10086 : Cut := ⟨10086,[(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10086 : AnnotatedLeaf := [⟨⟨6323634084575369,[7, 0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35966255278737094,[7, 0, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5232319661143130,[7, 0, 9, 8, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24535385013472341,[9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 8 .terminal)⟩]
def t10086 : CornerProof.Search := .done
def c10088 : Cut := ⟨10088,[(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f10088 : AnnotatedLeaf := [⟨⟨11564134144575115,[7, 0, 2, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨42332900642975991,[0, 9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10284181011682065,[7, 0, 9, 8, 1, 11, 4]⟩,.terminal⟩,⟨⟨7876378238694763,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t10088 : CornerProof.Search := .done
def c10090 : Cut := ⟨10090,[(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10090 : AnnotatedLeaf := [⟨⟨16456724743362889,[9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨1034968483371123,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27084864692076246,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨27481036119117676,[9, 8, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t10090 : CornerProof.Search := .done
def c10110 : Cut := ⟨10110,[(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(7074237752028440,10611356628042660),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10110 : AnnotatedLeaf := [⟨⟨1314002078052182,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9468479843553345,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨22523652590837882,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨38751459525484524,[0, 9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10110 : CornerProof.Search := .done
def c10112 : Cut := ⟨10112,[(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(7074237752028440,10611356628042660),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10112 : AnnotatedLeaf := [⟨⟨17323820018709325,[9, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨15287171568705725,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨28301974769466084,[8, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11144627681046799,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t10112 : CornerProof.Search := .done
def c10115 : Cut := ⟨10115,[(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(10611356628042660,14148475504056880),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10115 : AnnotatedLeaf := [⟨⟨1314002078052182,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9468479843553345,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨22523652590837882,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨38751459525484524,[0, 9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10115 : CornerProof.Search := .done
def c10122 : Cut := ⟨10122,[(14148475504056880,16506554754733027),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]⟩
def f10122 : AnnotatedLeaf := [⟨⟨26354897341350816,[0, 8, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21493693745053405,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20540485771045386,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3668517180478327,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t10122 : CornerProof.Search := .done
def c10125 : Cut := ⟨10125,[(14148475504056880,16506554754733027),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f10125 : AnnotatedLeaf := [⟨⟨27189399265076016,[9, 8, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨4795787978251735,[0, 8, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17594379748214510,[9, 2, 10, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨22478027046385673,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t10125 : CornerProof.Search := .done
def cuts : List Cut := [c9936,c9963,c9972,c10009,c10029,c10030,c10050,c10059,c10064,c10068,c10086,c10088,c10090,c10110,c10112,c10115,c10122,c10125]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9936,t9936,c9936.box),(f9963,t9963,c9963.box),(f9972,t9972,c9972.box),(f10009,t10009,c10009.box),(f10029,t10029,c10029.box),(f10030,t10030,c10030.box),(f10050,t10050,c10050.box),(f10059,t10059,c10059.box),(f10064,t10064,c10064.box),(f10068,t10068,c10068.box),(f10086,t10086,c10086.box),(f10088,t10088,c10088.box),(f10090,t10090,c10090.box),(f10110,t10110,c10110.box),(f10112,t10112,c10112.box),(f10115,t10115,c10115.box),(f10122,t10122,c10122.box),(f10125,t10125,c10125.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9936 : FifthStrict.CornerKernel.rawCheck f9936 t9936 c9936.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9936 : StrictCut c9936 := physical c9936 f9936 t9936 check9936
theorem check9963 : FifthStrict.CornerKernel.rawCheck f9963 t9963 c9963.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9963 : StrictCut c9963 := physical c9963 f9963 t9963 check9963
theorem check9972 : FifthStrict.CornerKernel.rawCheck f9972 t9972 c9972.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9972 : StrictCut c9972 := physical c9972 f9972 t9972 check9972
theorem check10009 : FifthStrict.CornerKernel.rawCheck f10009 t10009 c10009.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10009 : StrictCut c10009 := physical c10009 f10009 t10009 check10009
theorem check10029 : FifthStrict.CornerKernel.rawCheck f10029 t10029 c10029.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10029 : StrictCut c10029 := physical c10029 f10029 t10029 check10029
theorem check10030 : FifthStrict.CornerKernel.rawCheck f10030 t10030 c10030.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10030 : StrictCut c10030 := physical c10030 f10030 t10030 check10030
theorem check10050 : FifthStrict.CornerKernel.rawCheck f10050 t10050 c10050.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10050 : StrictCut c10050 := physical c10050 f10050 t10050 check10050
theorem check10059 : FifthStrict.CornerKernel.rawCheck f10059 t10059 c10059.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10059 : StrictCut c10059 := physical c10059 f10059 t10059 check10059
theorem check10064 : FifthStrict.CornerKernel.rawCheck f10064 t10064 c10064.box = true := check_of_batch batchCheckOK 8 rfl
theorem area10064 : StrictCut c10064 := physical c10064 f10064 t10064 check10064
theorem check10068 : FifthStrict.CornerKernel.rawCheck f10068 t10068 c10068.box = true := check_of_batch batchCheckOK 9 rfl
theorem area10068 : StrictCut c10068 := physical c10068 f10068 t10068 check10068
theorem check10086 : FifthStrict.CornerKernel.rawCheck f10086 t10086 c10086.box = true := check_of_batch batchCheckOK 10 rfl
theorem area10086 : StrictCut c10086 := physical c10086 f10086 t10086 check10086
theorem check10088 : FifthStrict.CornerKernel.rawCheck f10088 t10088 c10088.box = true := check_of_batch batchCheckOK 11 rfl
theorem area10088 : StrictCut c10088 := physical c10088 f10088 t10088 check10088
theorem check10090 : FifthStrict.CornerKernel.rawCheck f10090 t10090 c10090.box = true := check_of_batch batchCheckOK 12 rfl
theorem area10090 : StrictCut c10090 := physical c10090 f10090 t10090 check10090
theorem check10110 : FifthStrict.CornerKernel.rawCheck f10110 t10110 c10110.box = true := check_of_batch batchCheckOK 13 rfl
theorem area10110 : StrictCut c10110 := physical c10110 f10110 t10110 check10110
theorem check10112 : FifthStrict.CornerKernel.rawCheck f10112 t10112 c10112.box = true := check_of_batch batchCheckOK 14 rfl
theorem area10112 : StrictCut c10112 := physical c10112 f10112 t10112 check10112
theorem check10115 : FifthStrict.CornerKernel.rawCheck f10115 t10115 c10115.box = true := check_of_batch batchCheckOK 15 rfl
theorem area10115 : StrictCut c10115 := physical c10115 f10115 t10115 check10115
theorem check10122 : FifthStrict.CornerKernel.rawCheck f10122 t10122 c10122.box = true := check_of_batch batchCheckOK 16 rfl
theorem area10122 : StrictCut c10122 := physical c10122 f10122 t10122 check10122
theorem check10125 : FifthStrict.CornerKernel.rawCheck f10125 t10125 c10125.box = true := check_of_batch batchCheckOK 17 rfl
theorem area10125 : StrictCut c10125 := physical c10125 f10125 t10125 check10125
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9936
  · exact area9963
  · exact area9972
  · exact area10009
  · exact area10029
  · exact area10030
  · exact area10050
  · exact area10059
  · exact area10064
  · exact area10068
  · exact area10086
  · exact area10088
  · exact area10090
  · exact area10110
  · exact area10112
  · exact area10115
  · exact area10122
  · exact area10125
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0459
