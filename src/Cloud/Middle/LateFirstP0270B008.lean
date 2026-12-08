import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR00L : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 8, 1, 6, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR01L : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 8, 1, 6, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR02L : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR02LL : Box := [(0,4716158501352293),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR02LLL : Box := [(0,4716158501352293),(123799160660497704,124241300519999481),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR02LLLL : Box := [(0,4716158501352293),(123799160660497704,124241300519999481),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def boxR02LLLLL : Box := [(0,4716158501352293),(123799160660497704,124241300519999481),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10494513031680097),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def boxR02LLLLLL : Box := [(0,4716158501352293),(123799160660497704,124241300519999481),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10225422953944710,10494513031680097),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def boxR02LLLLLLL : Box := [(0,2358079250676146),(123799160660497704,124241300519999481),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10225422953944710,10494513031680097),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def ruleR02LLLLLLL : FullHigh.Rule := .corner [⟨⟨39118996285541888,[7, 2, 9, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨32938597752386048,[2, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done
def boxR02LLLLLLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,124241300519999481),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10225422953944710,10494513031680097),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def ruleR02LLLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done
def boxR02LLLLLR : Box := [(0,4716158501352293),(123799160660497704,124241300519999481),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10225422953944710,10494513031680097),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def ruleR02LLLLLR : FullHigh.Rule := .corner [⟨⟨39211165754872832,[7, 0, 9, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨32846428283055104,[7, 0, 2, 1, 11, 6, 4]⟩,.terminal⟩] .done
def boxR02LLLLR : Box := [(0,4716158501352293),(123799160660497704,124241300519999481),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10494513031680097,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def ruleR02LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR02LLLR : Box := [(0,4716158501352293),(123799160660497704,124241300519999481),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def ruleR02LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done
def boxR02LLR : Box := [(0,4716158501352293),(124241300519999481,124683440379501259),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR02LR : Box := [(0,4716158501352293),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(0,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(11839963420357033,12916323731298582),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def boxR03L : Box := [(0,9432317002704587),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(11839963420357033,12916323731298582),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(0,9432317002704587),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(11839963420357033,12916323731298582),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(4716158501352293,9432317002704587),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def boxR04L : Box := [(4716158501352293,9432317002704587),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-2719696793371279,0),(0,2152720621883097)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩] .done
def boxR04R : Box := [(4716158501352293,9432317002704587),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def boxR04RL : Box := [(4716158501352293,9432317002704587),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def boxR04RLL : Box := [(4716158501352293,9432317002704587),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9149062643003162,9418152720738549),(-2719696793371279,0),(0,2152720621883097)]
def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩] .done
def boxR04RLR : Box := [(4716158501352293,9432317002704587),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def boxR04RLRL : Box := [(4716158501352293,9432317002704587),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def ruleR04RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR04RLRR : Box := [(4716158501352293,9432317002704587),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def ruleR04RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] (.branch (2,1) .done (.branch (2,0) .done .done))
def boxR04RR : Box := [(4716158501352293,9432317002704587),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩] .done
def boxR05 : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9625583115255682),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6142065376731233)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done
def boxR06 : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6080560617340159)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done
def boxR07 : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9398266626223933),(-15785599479813643,-13598483966856393),(8643579341403038,9687242798473936),(-2719696793371279,-365956020536663),(4305441243766194,5661306476797402)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done
def boxR08 : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9616877116744020),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,-156368581942005),(4305441243766194,5759926661725532)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done
def boxR09 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-2719696793371279,0),(0,2152720621883097)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨8557731804175104,[0, 9, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨25411048835368960,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨38088813398383872,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩] .done
def boxR10 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-12238635570170754,-11348596922004880),(8610882487532388,8933284736504707),(-13301378617134999,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(1522120116875216,2152720621883097)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR11 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,9569536718612982),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-2719696793371279,0),(751126919099480,2152720621883097)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,.terminal⟩] .done
def boxR12 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-2719696793371279,0),(0,2152720621883097)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩] (.branch (1,0) .done .done)
def boxR13 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-2719696793371279,0),(4305441243766194,6065781604802980)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done
def boxR14 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(223723697393018,2152720621883097)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨13096889195512320,[0, 9, 5, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨55660463948840448,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨3300240893575168,[0, 9, 5, 1, 4, 7]⟩,.terminal⟩] .done
def boxR15 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9389112429477355),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(674802794918566,2152720621883097)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02LLLLLLL,boxR02LLLLLLL),(ruleR02LLLLLLR,boxR02LLLLLLR),(ruleR02LLLLLR,boxR02LLLLLR),(ruleR02LLLLR,boxR02LLLLR),(ruleR02LLLR,boxR02LLLR),(ruleR02LLR,boxR02LLR),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04L,boxR04L),(ruleR04RLL,boxR04RLL),(ruleR04RLRL,boxR04RLRL),(ruleR04RLRR,boxR04RLRR),(ruleR04RR,boxR04RR),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((270,8439,1,0),boxR00),((270,8439,2,0),boxR01),((270,8441,4,0),boxR02),((270,8459,20,0),boxR03),((270,8484,12,0),boxR04),((270,8486,13,0),boxR05),((270,8493,8,0),boxR06),((270,8495,2,0),boxR07),((270,8498,2,0),boxR08),((270,8507,12,0),boxR09),((270,8508,1,0),boxR10),((270,8508,5,0),boxR11),((270,8508,12,0),boxR12),((270,8508,15,0),boxR13),((270,8509,11,0),boxR14),((270,8509,12,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 270 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 270 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (270,8439,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (270,8439,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02LLLLLLL : EfficientHigh.check ruleR02LLLLLLL boxR02LLLLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02LLLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLLLLL boxR02LLLLLLL).symm.trans geometryR02LLLLLLL) hit
theorem geometryR02LLLLLLR : EfficientHigh.check ruleR02LLLLLLR boxR02LLLLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LLLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLLLLR boxR02LLLLLLR).symm.trans geometryR02LLLLLLR) hit
theorem areaR02LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLLLL 0 hit with left | right
  · exact areaR02LLLLLLL p w left
  · exact areaR02LLLLLLR p w right
theorem geometryR02LLLLLR : EfficientHigh.check ruleR02LLLLLR boxR02LLLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLLLR boxR02LLLLLR).symm.trans geometryR02LLLLLR) hit
theorem areaR02LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLLL 3 hit with left | right
  · exact areaR02LLLLLL p w left
  · exact areaR02LLLLLR p w right
theorem geometryR02LLLLR : EfficientHigh.check ruleR02LLLLR boxR02LLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLLR boxR02LLLLR).symm.trans geometryR02LLLLR) hit
theorem areaR02LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLL 4 hit with left | right
  · exact areaR02LLLLL p w left
  · exact areaR02LLLLR p w right
theorem geometryR02LLLR : EfficientHigh.check ruleR02LLLR boxR02LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLR boxR02LLLR).symm.trans geometryR02LLLR) hit
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLL 7 hit with left | right
  · exact areaR02LLLL p w left
  · exact areaR02LLLR p w right
theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (270,8441,4,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (270,8459,20,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit
theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit
theorem geometryR04RLRL : EfficientHigh.check ruleR04RLRL boxR04RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR04RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRL boxR04RLRL).symm.trans geometryR04RLRL) hit
theorem geometryR04RLRR : EfficientHigh.check ruleR04RLRR boxR04RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR04RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRR boxR04RLRR).symm.trans geometryR04RLRR) hit
theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLR 2 hit with left | right
  · exact areaR04RLRL p w left
  · exact areaR04RLRR p w right
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right
theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (270,8484,12,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (270,8486,13,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (270,8493,8,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (270,8495,2,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (270,8498,2,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (270,8507,12,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (270,8508,1,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (270,8508,5,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (270,8508,12,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (270,8508,15,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (270,8509,11,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (270,8509,12,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0270B008
