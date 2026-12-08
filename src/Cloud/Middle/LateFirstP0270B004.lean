import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨55197426303581184,[6, 4, 7, 0, 2, 8, 1]⟩,.terminal⟩,⟨⟨16860167734346752,[6, 4, 7, 0, 2, 8, 3, 1]⟩,.terminal⟩] .done
def boxR01 : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨42873541995598080,[0, 9, 10, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨29184052042329856,[0, 2, 3, 1, 6, 4, 7]⟩,.terminal⟩] (.branch (2,1) .done .done)
def boxR02 : Box := [(1179039625338073,2358079250676146),(125567720098504814,126009859958006591),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(444821616059294,2152720621883097)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR03 : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(397542466883188,2152720621883097)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done
def boxR04 : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(399211320761107,2152720621883097)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done
def boxR05 : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(401718204457686,2152720621883097)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done
def boxR06 : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(308690409402841,2152720621883097)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done
def boxR07 : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-2719696793371279,-1359848396685640),(355559550868870,2152720621883097)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done
def boxR08 : Box := [(0,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(182539179520640,2152720621883097)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done
def boxR09 : Box := [(0,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-2719696793371279,-1359848396685640),(220510649274867,2152720621883097)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done
def boxR10 : Box := [(589519812669036,1179039625338073),(125567720098504814,126451999817508369),(0,3537118876014220),(-11558711371827934,-10878787173485114),(8341792409797000,8610882487532388),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-2719696793371279,-1359848396685640),(4305441243766194,5790327040074193)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 10, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done
def boxR11 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8072702332061613),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def boxR11L : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8072702332061613),(-13598483966856393,-12918559768513574),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def boxR11LL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(7534522176590839,8072702332061613),(-13598483966856393,-12918559768513574),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def boxR11LLL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(7534522176590839,7803612254326226),(-13598483966856393,-12918559768513574),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨17452946301555200,[7, 0, 2, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨28524099246436864,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨21522664846251776,[0, 2, 5, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨4557883643684096,[7, 0, 2, 8, 1, 6, 4]⟩,.terminal⟩] .done
def boxR11LLR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(7803612254326226,8072702332061613),(-13598483966856393,-12918559768513574),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def boxR11LLRL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(7803612254326226,8072702332061613),(-13598483966856393,-12918559768513574),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,1076360310941548)]
def ruleR11LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done
def boxR11LLRR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(7803612254326226,8072702332061613),(-13598483966856393,-12918559768513574),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]
def ruleR11LLRR : FullHigh.Rule := .corner [⟨⟨14394277582527744,[7, 0, 2, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨27197711638298624,[0, 2, 5, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨16659937243243520,[7, 0, 2, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨13805667573858048,[0, 9, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done
def boxR11LR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(7534522176590839,8072702332061613),(-13598483966856393,-12918559768513574),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def boxR11LRL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(7534522176590839,7803612254326226),(-13598483966856393,-12918559768513574),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def boxR11LRLL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(7534522176590839,7803612254326226),(-13598483966856393,-12918559768513574),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,1076360310941548)]
def ruleR11LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done
def boxR11LRLR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(7534522176590839,7803612254326226),(-13598483966856393,-12918559768513574),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]
def ruleR11LRLR : FullHigh.Rule := .corner [⟨⟨39836594568245760,[0, 2, 5, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨19588235150880512,[7, 0, 2, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨12632764318801664,[0, 9, 8, 1, 11, 4, 7]⟩,.terminal⟩] (.branch (2,3) .done .done)
def boxR11LRR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(7803612254326226,8072702332061613),(-13598483966856393,-12918559768513574),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def boxR11LRRL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(7803612254326226,8072702332061613),(-13598483966856393,-12918559768513574),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,1076360310941548)]
def ruleR11LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done
def boxR11LRRR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(7803612254326226,8072702332061613),(-13598483966856393,-12918559768513574),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]
def ruleR11LRRR : FullHigh.Rule := .corner [⟨⟨13767562197428992,[7, 0, 2, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨26299897498291712,[0, 2, 5, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨17667380339481856,[7, 0, 2, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨14322754002725376,[0, 9, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done
def boxR11R : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8072702332061613),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def boxR11RL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(7534522176590839,8072702332061613),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def ruleR11RL : FullHigh.Rule := .corner [⟨⟨17452946301555200,[7, 0, 2, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨28524099246436864,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨21522664846251776,[0, 2, 5, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨4557883643684096,[7, 0, 2, 8, 1, 6, 4]⟩,.terminal⟩] .done
def boxR11RR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(7534522176590839,8072702332061613),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def boxR11RRL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(7534522176590839,7803612254326226),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨17452946301555200,[7, 0, 2, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨28524099246436864,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨21522664846251776,[0, 2, 5, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨4557883643684096,[7, 0, 2, 8, 1, 6, 4]⟩,.terminal⟩] .done
def boxR11RRR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(7803612254326226,8072702332061613),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def boxR11RRRL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(7803612254326226,8072702332061613),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,1076360310941548)]
def ruleR11RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done
def boxR11RRRR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(7803612254326226,8072702332061613),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]
def ruleR11RRRR : FullHigh.Rule := .corner [⟨⟨15695620307863552,[7, 0, 2, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨12424145639264256,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨23768252601145344,[0, 2, 5, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨11835909636286208,[7, 0, 2, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨8333665853368576,[0, 9, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done
def boxR12 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨50897348274980864,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨428782227518208,[7, 0, 2, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨20731463535428864,[0, 9, 1, 11, 6, 4, 7]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done (.branch (0,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)) .done)
def boxR13 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8341792409797000,8610882487532388),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(688085171227577,2152720621883097)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR14 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8341792409797000,8610882487532388),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(977647892293050,2152720621883097)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR15 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(338816968894158,2152720621883097)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11LLL,boxR11LLL),(ruleR11LLRL,boxR11LLRL),(ruleR11LLRR,boxR11LLRR),(ruleR11LRLL,boxR11LRLL),(ruleR11LRLR,boxR11LRLR),(ruleR11LRRL,boxR11LRRL),(ruleR11LRRR,boxR11LRRR),(ruleR11RL,boxR11RL),(ruleR11RRL,boxR11RRL),(ruleR11RRRL,boxR11RRRL),(ruleR11RRRR,boxR11RRRR),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((270,7915,11,0),boxR00),((270,7925,5,0),boxR01),((270,7930,0,0),boxR02),((270,7932,1,0),boxR03),((270,7933,1,0),boxR04),((270,7933,3,0),boxR05),((270,7943,3,0),boxR06),((270,7943,8,0),boxR07),((270,7946,2,0),boxR08),((270,7946,6,0),boxR09),((270,7961,0,0),boxR10),((270,7988,3,0),boxR11),((270,8005,2,0),boxR12),((270,8020,0,0),boxR13),((270,8020,1,0),boxR14),((270,8022,3,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 270 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 270 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (270,7915,11,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (270,7925,5,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (270,7930,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (270,7932,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (270,7933,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (270,7933,3,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (270,7943,3,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (270,7943,8,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (270,7946,2,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (270,7946,6,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (270,7961,0,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit
theorem geometryR11LLRL : EfficientHigh.check ruleR11LLRL boxR11LLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR11LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLRL boxR11LLRL).symm.trans geometryR11LLRL) hit
theorem geometryR11LLRR : EfficientHigh.check ruleR11LLRR boxR11LLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR11LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLRR boxR11LLRR).symm.trans geometryR11LLRR) hit
theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LLR 8 hit with left | right
  · exact areaR11LLRL p w left
  · exact areaR11LLRR p w right
theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 4 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right
theorem geometryR11LRLL : EfficientHigh.check ruleR11LRLL boxR11LRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR11LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLL boxR11LRLL).symm.trans geometryR11LRLL) hit
theorem geometryR11LRLR : EfficientHigh.check ruleR11LRLR boxR11LRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR11LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLR boxR11LRLR).symm.trans geometryR11LRLR) hit
theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRL 8 hit with left | right
  · exact areaR11LRLL p w left
  · exact areaR11LRLR p w right
theorem geometryR11LRRL : EfficientHigh.check ruleR11LRRL boxR11LRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR11LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRL boxR11LRRL).symm.trans geometryR11LRRL) hit
theorem geometryR11LRRR : EfficientHigh.check ruleR11LRRR boxR11LRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR11LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRR boxR11LRRR).symm.trans geometryR11LRRR) hit
theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRR 8 hit with left | right
  · exact areaR11LRRL p w left
  · exact areaR11LRRR p w right
theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 4 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right
theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right
theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit
theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit
theorem geometryR11RRRL : EfficientHigh.check ruleR11RRRL boxR11RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR11RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRL boxR11RRRL).symm.trans geometryR11RRRL) hit
theorem geometryR11RRRR : EfficientHigh.check ruleR11RRRR boxR11RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR11RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRR boxR11RRRR).symm.trans geometryR11RRRR) hit
theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRR 8 hit with left | right
  · exact areaR11RRRL p w left
  · exact areaR11RRRR p w right
theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right
theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right
theorem source_R11 : stationaryView.lookup (270,7988,3,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (270,8005,2,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (270,8020,0,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (270,8020,1,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (270,8022,3,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0270B004
