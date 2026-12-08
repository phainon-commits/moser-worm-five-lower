import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨33751569247421184,[0, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨37493614627371264,[7, 0, 2, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨812410163135488,[7, 0, 2, 8, 3, 1, 4]⟩,.terminal⟩] .done
def boxR01 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def boxR01L : Box := [(2358079250676146,3537118876014219),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def boxR01LL : Box := [(2358079250676146,3537118876014219),(123799160660497704,124683440379501259),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨875080276625664,[7, 0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨60225113137368320,[0, 2, 5, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨10957400623933952,[0, 2, 5, 1, 4, 7]⟩,.terminal⟩] .done
def boxR01LR : Box := [(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) .done .done)))) .done)
def boxR01R : Box := [(3537118876014219,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨875080276625664,[7, 0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨60225113137368320,[0, 2, 5, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨10957400623933952,[0, 2, 5, 1, 4, 7]⟩,.terminal⟩] .done
def boxR02 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def boxR02L : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,3537118876014220),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR02R : Box := [(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def boxR03L : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,3537118876014220),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR03R : Box := [(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨66343418383553280,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨3279276560924672,[7, 9, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨2434899093449984,[4, 7, 0, 9, 5, 1]⟩,.terminal⟩] .done
def boxR05 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR05L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR05RL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-20397725950284588,-19717801751941769),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05RR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR05RRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19717801751941769,-19377839652770359),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05RRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19377839652770359,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR05RRRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19377839652770359,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨68493155708174592,[7, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨3564438329753344,[4, 7, 2, 9, 10, 1, 11]⟩,.terminal⟩] .done
def boxR05RRRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19377839652770359,-19037877553598949),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR05RRRRL : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(-19377839652770359,-19037877553598949),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR05RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05RRRRR : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(-19377839652770359,-19037877553598949),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR05RRRRRL : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(-19377839652770359,-19207858603184654),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR05RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05RRRRRR : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(-19207858603184654,-19037877553598949),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR05RRRRRRL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(-19207858603184654,-19037877553598949),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR05RRRRRRLL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(-19207858603184654,-19037877553598949),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR05RRRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR05RRRRRRLR : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(-19207858603184654,-19037877553598949),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR05RRRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR05RRRRRRR : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(-19207858603184654,-19037877553598949),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR05RRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]
def boxR06L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR06R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]
def boxR06RL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-20397725950284588,-19717801751941769),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]
def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR06RR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]
def ruleR06RR : FullHigh.Rule := .corner [⟨⟨68493155708174592,[7, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨3564438329753344,[4, 7, 2, 9, 10, 1, 11]⟩,.terminal⟩] .done
def boxR07 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨63675123661390080,[11, 4, 7, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨8382470376537856,[4, 7, 0, 2, 9, 1, 11]⟩,.terminal⟩] .done
def boxR08 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR08L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8072702332061613,8341792409797000),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR08L : FullHigh.Rule := .corner [⟨⟨42742378732667648,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11411456821417984,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17903758483842304,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR08R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8341792409797000,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR08RL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(8341792409797000,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR08RLL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(8341792409797000,8476337448664694),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨42742378732667648,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11411456821417984,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17903758483842304,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)
def boxR08RLR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(8476337448664694,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR08RLRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(8476337448664694,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR08RLRL : FullHigh.Rule := .corner [⟨⟨42742378732667648,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11411456821417984,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17903758483842304,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done)
def boxR08RLRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(8476337448664694,8610882487532388),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR08RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR08RR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8341792409797000,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR08RR : FullHigh.Rule := .corner [⟨⟨49252348810045696,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨22805245227882240,[0, 2, 9, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done
def boxR09 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9325891258196297,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3681338892588655)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done
def boxR10 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9339569230696576,10763603109415485),(-1359848396685640,0),(4305441243766194,5815699960086828)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR11 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9378240379688911,10763603109415485),(-4079545190056918,-2719696793371279),(4305441243766194,5764846033670501)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR12 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def boxR12L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(7534522176590839,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 2, 5, 1]⟩,.terminal⟩] .done
def boxR12R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def boxR12RL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-20397725950284588,-19717801751941769),(7534522176590839,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 2, 5, 1]⟩,.terminal⟩] .done
def boxR12RR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done
def boxR13 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9601458232771783,10763603109415485),(-2719696793371279,0),(4305441243766194,5883554434664524)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR14 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨12578956260478208,[7, 0, 9, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨59478637777449728,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩] .done
def boxR15 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8512644928428601),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(779428259733816,2152720621883097)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01LL,boxR01LL),(ruleR01LR,boxR01LR),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04,boxR04),(ruleR05L,boxR05L),(ruleR05RL,boxR05RL),(ruleR05RRL,boxR05RRL),(ruleR05RRRL,boxR05RRRL),(ruleR05RRRRL,boxR05RRRRL),(ruleR05RRRRRL,boxR05RRRRRL),(ruleR05RRRRRRLL,boxR05RRRRRRLL),(ruleR05RRRRRRLR,boxR05RRRRRRLR),(ruleR05RRRRRRR,boxR05RRRRRRR),(ruleR06L,boxR06L),(ruleR06RL,boxR06RL),(ruleR06RR,boxR06RR),(ruleR07,boxR07),(ruleR08L,boxR08L),(ruleR08RLL,boxR08RLL),(ruleR08RLRL,boxR08RLRL),(ruleR08RLRR,boxR08RLRR),(ruleR08RR,boxR08RR),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12L,boxR12L),(ruleR12RL,boxR12RL),(ruleR12RR,boxR12RR),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((270,7785,2,0),boxR00),((270,7795,8,0),boxR01),((270,7819,2,0),boxR02),((270,7819,3,0),boxR03),((270,7819,7,0),boxR04),((270,7821,12,0),boxR05),((270,7821,13,0),boxR06),((270,7822,11,0),boxR07),((270,7824,12,0),boxR08),((270,7824,14,0),boxR09),((270,7824,19,0),boxR10),((270,7824,21,0),boxR11),((270,7826,13,0),boxR12),((270,7828,15,0),boxR13),((270,7829,21,0),boxR14),((270,7830,7,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 270 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 270 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (270,7785,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (270,7795,8,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (270,7819,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (270,7819,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (270,7819,7,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit
theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit
theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit
theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit
theorem geometryR05RRRRL : EfficientHigh.check ruleR05RRRRL boxR05RRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRL boxR05RRRRL).symm.trans geometryR05RRRRL) hit
theorem geometryR05RRRRRL : EfficientHigh.check ruleR05RRRRRL boxR05RRRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR05RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRRL boxR05RRRRRL).symm.trans geometryR05RRRRRL) hit
theorem geometryR05RRRRRRLL : EfficientHigh.check ruleR05RRRRRRLL boxR05RRRRRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05RRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRRRLL boxR05RRRRRRLL).symm.trans geometryR05RRRRRRLL) hit
theorem geometryR05RRRRRRLR : EfficientHigh.check ruleR05RRRRRRLR boxR05RRRRRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05RRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRRRLR boxR05RRRRRRLR).symm.trans geometryR05RRRRRRLR) hit
theorem areaR05RRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRRRRL 6 hit with left | right
  · exact areaR05RRRRRRLL p w left
  · exact areaR05RRRRRRLR p w right
theorem geometryR05RRRRRRR : EfficientHigh.check ruleR05RRRRRRR boxR05RRRRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05RRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRRRR boxR05RRRRRRR).symm.trans geometryR05RRRRRRR) hit
theorem areaR05RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRRRR 0 hit with left | right
  · exact areaR05RRRRRRL p w left
  · exact areaR05RRRRRRR p w right
theorem areaR05RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRRR 3 hit with left | right
  · exact areaR05RRRRRL p w left
  · exact areaR05RRRRRR p w right
theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRR 1 hit with left | right
  · exact areaR05RRRRL p w left
  · exact areaR05RRRRR p w right
theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 5 hit with left | right
  · exact areaR05RRRL p w left
  · exact areaR05RRRR p w right
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (270,7821,12,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit
theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit
theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : stationaryView.lookup (270,7821,13,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (270,7822,11,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit
theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit
theorem geometryR08RLRL : EfficientHigh.check ruleR08RLRL boxR08RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR08RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRL boxR08RLRL).symm.trans geometryR08RLRL) hit
theorem geometryR08RLRR : EfficientHigh.check ruleR08RLRR boxR08RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR08RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRR boxR08RLRR).symm.trans geometryR08RLRR) hit
theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLR 6 hit with left | right
  · exact areaR08RLRL p w left
  · exact areaR08RLRR p w right
theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 4 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right
theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : stationaryView.lookup (270,7824,12,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (270,7824,14,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (270,7824,19,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (270,7824,21,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit
theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 31 rfl
theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit
theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 32 rfl
theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit
theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right
theorem source_R12 : stationaryView.lookup (270,7826,13,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 33 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (270,7828,15,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 34 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (270,7829,21,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 35 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (270,7830,7,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0270B002
