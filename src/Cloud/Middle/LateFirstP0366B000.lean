import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0366B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(-7139204082599607,-6799241983428197),(4305441243766194,4843621399236968)]
def boxR00L : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(-7139204082599607,-6799241983428197),(4305441243766194,4843621399236968)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨38076945008029952,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨29629292248487424,[9, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨4351356781410560,[12, 9, 0, 8, 1, 6, 4]⟩,.terminal⟩] (.branch (2,0) .done (.branch (1,1) .done (.branch (1,3) (.branch (1,0) (.branch (2,1) (.branch (0,0) (.branch (2,3) .done .done) .done) .done) .done) .done)))
def boxR00R : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(-7139204082599607,-6799241983428197),(4305441243766194,4843621399236968)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨44738728040444416,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2991526927032064,[9, 1, 4, 12]⟩,.terminal⟩,⟨⟨24327339070451456,[9, 3, 1, 4, 12]⟩,.terminal⟩] .done
def boxR01 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(845486338492146,4305441243766194)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 3, 1, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(913678042609939,4305441243766194)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 3, 1, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8744440517505747,12916323731298582),(-6799241983428197,-5439393586742557),(950841746735001,4305441243766194)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR04 : Box := [(7074237752028440,8253277377366513),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(-5779355685913967,-5439393586742557),(182880732516380,4305441243766194)]
def boxR04L : Box := [(7074237752028440,7663757564697476),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(-5779355685913967,-5439393586742557),(182880732516380,4305441243766194)]
def boxR04LL : Box := [(7074237752028440,7663757564697476),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(-5779355685913967,-5439393586742557),(182880732516380,4305441243766194)]
def boxR04LLL : Box := [(7074237752028440,7663757564697476),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(4079545190056917,4419507289228326),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(-5779355685913967,-5439393586742557),(182880732516380,4305441243766194)]
def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨43454047894660864,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨27387325406105088,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨1216220737161984,[9, 1, 4, 0]⟩,.terminal⟩] (.branch (0,3) (.branch (2,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done)) .done)
def boxR04LLR : Box := [(7074237752028440,7663757564697476),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(4419507289228326,4759469388399736),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(-5779355685913967,-5439393586742557),(182880732516380,4305441243766194)]
def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨44445267175563264,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨26305344360895488,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨1306982501469184,[9, 1, 4, 0]⟩,.terminal⟩] .done
def boxR04LR : Box := [(7074237752028440,7663757564697476),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(4759469388399736,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(-5779355685913967,-5439393586742557),(182880732516380,4305441243766194)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨44445267175563264,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨26305344360895488,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨1306982501469184,[9, 1, 4, 0]⟩,.terminal⟩] .done
def boxR04R : Box := [(7663757564697476,8253277377366513),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(-5779355685913967,-5439393586742557),(182880732516380,4305441243766194)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨44445267175563264,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨26305344360895488,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨1306982501469184,[9, 1, 4, 0]⟩,.terminal⟩] .done
def boxR05 : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def boxR05L : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 8, 5, 1]⟩,.terminal⟩] .done
def boxR05R : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨49726815014635264,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9295758494299648,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨13035020528993024,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done
def boxR06 : Box := [(4716158501352293,9432317002704587),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(10763603109415485,11301783264886259),(4079545190056917,5439393586742556),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]
def boxR06L : Box := [(4716158501352293,9432317002704587),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(10763603109415485,11032693187150872),(4079545190056917,5439393586742556),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR06R : Box := [(4716158501352293,9432317002704587),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(11032693187150872,11301783264886259),(4079545190056917,5439393586742556),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done
def boxR07 : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]
def boxR07L : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]
def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR07R : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]
def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done
def boxR08 : Box := [(4716158501352293,9432317002704587),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(9301435631355765,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(0,2719696793371278),(9687242798473936,10225422953944710),(0,2719696793371278),(8610882487532388,11876050584027169),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR10 : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,11998694050231603),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]
def boxR10L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,11998694050231603),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]
def boxR10LL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(0,5439393586742556),(8610882487532388,11998694050231603),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]
def boxR10LLL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(0,5439393586742556),(8610882487532388,11998694050231603),(-5439393586742557,-2719696793371279),(1076360310941548,1614540466412322)]
def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 4]⟩,.terminal⟩] .done
def boxR10LLR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(0,5439393586742556),(8610882487532388,11998694050231603),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]
def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR10LR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(2719696793371278,5439393586742556),(10225422953944710,10763603109415485),(0,5439393586742556),(8610882487532388,11998694050231603),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]
def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 4]⟩,.terminal⟩] .done
def boxR10R : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(15917034942063990,17685594380071100),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,11998694050231603),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]
def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 4]⟩,.terminal⟩] .done
def boxR11 : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]
def boxR11L : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,5919981710178516)]
def boxR11LL : Box := [(0,1179039625338073),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,5919981710178516)]
def boxR11LLL : Box := [(0,1179039625338073),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,5919981710178516)]
def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR11LLR : Box := [(0,1179039625338073),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,5919981710178516)]
def boxR11LLRL : Box := [(0,1179039625338073),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,5919981710178516)]
def ruleR11LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done
def boxR11LLRR : Box := [(0,1179039625338073),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,5919981710178516)]
def ruleR11LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4, 12]⟩,.terminal⟩] .done
def boxR11LR : Box := [(1179039625338073,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,5919981710178516)]
def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR11R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5919981710178516,6458161865649291)]
def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR12 : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨63138685151516928,[4, 12, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨8918908886411008,[2, 1, 6, 4, 7, 12, 0]⟩,.terminal⟩] (.branch (2,3) .done (.branch (0,3) (.branch (1,1) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done))
def boxR13 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨55091992227983872,[4, 12, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨136561938408448,[4, 12, 0, 2, 3, 1]⟩,.terminal⟩,⟨⟨16829039871535616,[0, 2, 1, 6, 4, 12]⟩,.terminal⟩] .done
def boxR14 : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def boxR14L : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-4079545190056918,-3399620991714099),(0,2152720621883097)]
def ruleR14L : FullHigh.Rule := .corner [⟨⟨57835463752035328,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨14222130285892608,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done
def boxR14R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-3399620991714099,-2719696793371279),(0,2152720621883097)]
def boxR14RL : Box := [(7074237752028440,8253277377366513),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-3399620991714099,-2719696793371279),(0,2152720621883097)]
def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR14RR : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-3399620991714099,-2719696793371279),(0,2152720621883097)]
def ruleR14RR : FullHigh.Rule := .corner [⟨⟨57835463752035328,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨14222130285892608,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done
def boxR15 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(10878787173485113,12269825159318115),(8610882487532388,9390387128315886),(3830596110575056,5439393586742556),(11043010753753193,11705919722199860),(-2719696793371279,0),(1439795756838764,2152720621883097)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04LLL,boxR04LLL),(ruleR04LLR,boxR04LLR),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R),(ruleR05L,boxR05L),(ruleR05R,boxR05R),(ruleR06L,boxR06L),(ruleR06R,boxR06R),(ruleR07L,boxR07L),(ruleR07R,boxR07R),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10LLL,boxR10LLL),(ruleR10LLR,boxR10LLR),(ruleR10LR,boxR10LR),(ruleR10R,boxR10R),(ruleR11LLL,boxR11LLL),(ruleR11LLRL,boxR11LLRL),(ruleR11LLRR,boxR11LLRR),(ruleR11LR,boxR11LR),(ruleR11R,boxR11R),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14L,boxR14L),(ruleR14RL,boxR14RL),(ruleR14RR,boxR14RR),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((366,637,1,0),boxR01),((366,637,3,0),boxR02),((366,637,5,0),boxR03),((366,659,0,0),boxR04),((366,994,2,0),boxR05),((366,2322,0,0),boxR06),((366,2322,2,0),boxR07),((366,2324,0,0),boxR08),((366,2471,0,0),boxR09),((366,2471,1,0),boxR10),((366,2648,2,0),boxR11),((366,3556,1,0),boxR12),((366,3556,8,0),boxR13),((366,3650,2,0),boxR14),((366,4976,2,0),boxR15)]
private def batchLook_tailAdaptiveView : List (Later.SourceId × Box) := [((366,55,0,0),boxR00)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart stationaryView 366 batchLook_stationaryView && CloudMiddle.checkLookupPart tailAdaptiveView 366 batchLook_tailAdaptiveView)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 366 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_tailAdaptiveView : CloudMiddle.checkLookupPart tailAdaptiveView 366 batchLook_tailAdaptiveView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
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
theorem source_R00 : tailAdaptiveView.lookup (366,55,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_tailAdaptiveView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (366,637,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (366,637,3,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (366,637,5,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit
theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (366,659,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (366,994,2,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : stationaryView.lookup (366,2322,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit
theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : stationaryView.lookup (366,2322,2,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (366,2324,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (366,2471,0,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit
theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit
theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right
theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit
theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right
theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right
theorem source_R10 : stationaryView.lookup (366,2471,1,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit
theorem geometryR11LLRL : EfficientHigh.check ruleR11LLRL boxR11LLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR11LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLRL boxR11LLRL).symm.trans geometryR11LLRL) hit
theorem geometryR11LLRR : EfficientHigh.check ruleR11LLRR boxR11LLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR11LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLRR boxR11LLRR).symm.trans geometryR11LLRR) hit
theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LLR 5 hit with left | right
  · exact areaR11LLRL p w left
  · exact areaR11LLRR p w right
theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right
theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit
theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 0 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right
theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right
theorem source_R11 : stationaryView.lookup (366,2648,2,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (366,3556,1,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (366,3556,8,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit
theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit
theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit
theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 0 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right
theorem source_R14 : stationaryView.lookup (366,3650,2,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 31 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (366,4976,2,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
end FifthStrict.CloudMiddle.LateFirstP0366B000
