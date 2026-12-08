import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0382B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,11294675503810359),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 10, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(1934043117800554,4329110001679833),(16318180760227669,21757574346970226),(8610882487532388,9712406030887922),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,16902770329714513),(0,2719696793371278),(6458161865649291,7534522176590839)]
def boxR02L : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,16902770329714513),(0,2719696793371278),(6458161865649291,6996342021120065)]
def boxR02LL : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(14148475504056880,15917034942063990),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,16902770329714513),(0,2719696793371278),(6458161865649291,6996342021120065)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR02LR : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(15917034942063990,17685594380071100),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,16902770329714513),(0,2719696793371278),(6458161865649291,6996342021120065)]
def boxR02LRL : Box := [(0,2358079250676146),(148558992792597245,155633230544625685),(15917034942063990,17685594380071100),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,16902770329714513),(0,2719696793371278),(6458161865649291,6996342021120065)]
def boxR02LRLL : Box := [(0,2358079250676146),(148558992792597245,155633230544625685),(15917034942063990,17685594380071100),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,16902770329714513),(0,2719696793371278),(6458161865649291,6996342021120065)]
def ruleR02LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 4, 6, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)
def boxR02LRLR : Box := [(0,2358079250676146),(148558992792597245,155633230544625685),(15917034942063990,17685594380071100),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,16902770329714513),(0,2719696793371278),(6458161865649291,6996342021120065)]
def boxR02LRLRL : Box := [(0,2358079250676146),(148558992792597245,155633230544625685),(15917034942063990,17685594380071100),(19037877553598947,21757574346970226),(7534522176590839,8072702332061613),(13598483966856391,16318180760227669),(12916323731298582,16902770329714513),(0,2719696793371278),(6458161865649291,6996342021120065)]
def ruleR02LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR02LRLRR : Box := [(0,2358079250676146),(148558992792597245,155633230544625685),(15917034942063990,17685594380071100),(19037877553598947,21757574346970226),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,16902770329714513),(0,2719696793371278),(6458161865649291,6996342021120065)]
def boxR02LRLRRL : Box := [(0,2358079250676146),(148558992792597245,155633230544625685),(15917034942063990,17685594380071100),(19037877553598947,21757574346970226),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,16902770329714513),(0,2719696793371278),(6458161865649291,6727251943384678)]
def boxR02LRLRRLL : Box := [(0,2358079250676146),(148558992792597245,155633230544625685),(15917034942063990,16801314661067545),(19037877553598947,21757574346970226),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,16902770329714513),(0,2719696793371278),(6458161865649291,6727251943384678)]
def ruleR02LRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR02LRLRRLR : Box := [(0,2358079250676146),(148558992792597245,155633230544625685),(16801314661067545,17685594380071100),(19037877553598947,21757574346970226),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,16902770329714513),(0,2719696793371278),(6458161865649291,6727251943384678)]
def boxR02LRLRRLRL : Box := [(0,2358079250676146),(148558992792597245,155633230544625685),(16801314661067545,17685594380071100),(19037877553598947,21757574346970226),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,14909547030506547),(0,2719696793371278),(6458161865649291,6727251943384678)]
def ruleR02LRLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR02LRLRRLRR : Box := [(0,2358079250676146),(148558992792597245,155633230544625685),(16801314661067545,17685594380071100),(19037877553598947,21757574346970226),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(14909547030506547,16902770329714513),(0,2719696793371278),(6458161865649291,6727251943384678)]
def ruleR02LRLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 5, 11, 6, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR02LRLRRR : Box := [(0,2358079250676146),(148558992792597245,155633230544625685),(15917034942063990,17685594380071100),(19037877553598947,21757574346970226),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,16902770329714513),(0,2719696793371278),(6727251943384678,6996342021120065)]
def ruleR02LRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR02LRR : Box := [(2358079250676146,4716158501352293),(148558992792597245,155633230544625685),(15917034942063990,17685594380071100),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,16902770329714513),(0,2719696793371278),(6458161865649291,6996342021120065)]
def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR02R : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,16902770329714513),(0,2719696793371278),(6996342021120065,7534522176590839)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR03 : Box := [(4716158501352293,7074237752028440),(162707468296654125,169781706048682566),(17685594380071100,19454153818078210),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,14818654301963046),(0,1359848396685639),(4305441243766194,8610882487532388)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 5, 6]⟩,.terminal⟩] .done
def boxR04 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(9473670574928981,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)
def boxR05 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(9002817432447545,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(10319014959960873,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done
def boxR07 : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]
def boxR07L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,7534522176590839)]
def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR07R : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(7534522176590839,8610882487532388)]
def ruleR07R : FullHigh.Rule := .corner [⟨⟨34326068552240128,[12, 0, 2, 1, 3, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37731525485687808,[12, 0, 9, 3, 11, 4]⟩,.terminal⟩] .done
def boxR08 : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(9926904194516264,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 6, 4, 12]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,3) (.branch (2,3) .done (.branch (0,1) .done .done)) .done) .done))
def boxR09 : Box := [(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(9141596755684892,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12621937474888211),(2719696793371278,4079545190056917),(5381801554707742,5919981710178516)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done
def boxR10 : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨30853223774136832,[11, 4, 12, 0, 9, 2, 1, 3]⟩,.terminal⟩,⟨⟨41204370263791104,[4, 0, 9, 2, 1, 3, 11, 6]⟩,.terminal⟩] .done
def boxR11 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(9584282584656903,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done
def boxR12 : Box := [(0,589519812669036),(123799160660497704,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5779355685913965),(6458161865649291,6996342021120065)]
def boxR12L : Box := [(0,589519812669036),(123799160660497704,127336279536511924),(14148475504056880,15917034942063990),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5779355685913965),(6458161865649291,6996342021120065)]
def boxR12LL : Box := [(0,589519812669036),(123799160660497704,127336279536511924),(14148475504056880,15917034942063990),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5609374636328260),(6458161865649291,6996342021120065)]
def boxR12LLL : Box := [(0,589519812669036),(123799160660497704,127336279536511924),(14148475504056880,15917034942063990),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5609374636328260),(6458161865649291,6727251943384678)]
def boxR12LLLL : Box := [(0,589519812669036),(123799160660497704,127336279536511924),(14148475504056880,15917034942063990),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5609374636328260),(6458161865649291,6727251943384678)]
def ruleR12LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 4, 7]⟩,.terminal⟩] .done
def boxR12LLLR : Box := [(0,589519812669036),(123799160660497704,127336279536511924),(14148475504056880,15917034942063990),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5609374636328260),(6458161865649291,6727251943384678)]
def ruleR12LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR12LLR : Box := [(0,589519812669036),(123799160660497704,127336279536511924),(14148475504056880,15917034942063990),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5609374636328260),(6727251943384678,6996342021120065)]
def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3, 11]⟩,.terminal⟩] .done
def boxR12LR : Box := [(0,589519812669036),(123799160660497704,127336279536511924),(14148475504056880,15917034942063990),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5609374636328260,5779355685913965),(6458161865649291,6996342021120065)]
def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3, 11]⟩,.terminal⟩] .done
def boxR12R : Box := [(0,589519812669036),(123799160660497704,127336279536511924),(15917034942063990,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5779355685913965),(6458161865649291,6996342021120065)]
def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3, 11]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02LL,boxR02LL),(ruleR02LRLL,boxR02LRLL),(ruleR02LRLRL,boxR02LRLRL),(ruleR02LRLRRLL,boxR02LRLRRLL),(ruleR02LRLRRLRL,boxR02LRLRRLRL),(ruleR02LRLRRLRR,boxR02LRLRRLRR),(ruleR02LRLRRR,boxR02LRLRRR),(ruleR02LRR,boxR02LRR),(ruleR02R,boxR02R),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07L,boxR07L),(ruleR07R,boxR07R),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12LLLL,boxR12LLLL),(ruleR12LLLR,boxR12LLLR),(ruleR12LLR,boxR12LLR),(ruleR12LR,boxR12LR),(ruleR12R,boxR12R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((382,13472,4,0),boxR00),((382,13571,8,0),boxR01),((382,14559,0,0),boxR02),((382,14570,0,0),boxR03),((382,14772,2,0),boxR04),((382,14772,5,0),boxR05),((382,14773,3,0),boxR06),((382,14773,6,0),boxR07),((382,14773,7,0),boxR08),((382,15118,1,0),boxR09),((382,15118,7,0),boxR10),((382,15257,2,0),boxR11)]
private def batchLook_tailAdaptiveView : List (Later.SourceId × Box) := [((382,15436,0,0),boxR12)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart stationaryView 382 batchLook_stationaryView && CloudMiddle.checkLookupPart tailAdaptiveView 382 batchLook_tailAdaptiveView)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 382 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_tailAdaptiveView : CloudMiddle.checkLookupPart tailAdaptiveView 382 batchLook_tailAdaptiveView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (382,13472,4,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (382,13571,8,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit
theorem geometryR02LRLL : EfficientHigh.check ruleR02LRLL boxR02LRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLL boxR02LRLL).symm.trans geometryR02LRLL) hit
theorem geometryR02LRLRL : EfficientHigh.check ruleR02LRLRL boxR02LRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLRL boxR02LRLRL).symm.trans geometryR02LRLRL) hit
theorem geometryR02LRLRRLL : EfficientHigh.check ruleR02LRLRRLL boxR02LRLRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLRRLL boxR02LRLRRLL).symm.trans geometryR02LRLRRLL) hit
theorem geometryR02LRLRRLRL : EfficientHigh.check ruleR02LRLRRLRL boxR02LRLRRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLRRLRL boxR02LRLRRLRL).symm.trans geometryR02LRLRRLRL) hit
theorem geometryR02LRLRRLRR : EfficientHigh.check ruleR02LRLRRLRR boxR02LRLRRLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLRRLRR boxR02LRLRRLRR).symm.trans geometryR02LRLRRLRR) hit
theorem areaR02LRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRLRRLR 6 hit with left | right
  · exact areaR02LRLRRLRL p w left
  · exact areaR02LRLRRLRR p w right
theorem areaR02LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRLRRL 2 hit with left | right
  · exact areaR02LRLRRLL p w left
  · exact areaR02LRLRRLR p w right
theorem geometryR02LRLRRR : EfficientHigh.check ruleR02LRLRRR boxR02LRLRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLRRR boxR02LRLRRR).symm.trans geometryR02LRLRRR) hit
theorem areaR02LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRLRR 8 hit with left | right
  · exact areaR02LRLRRL p w left
  · exact areaR02LRLRRR p w right
theorem areaR02LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRLR 4 hit with left | right
  · exact areaR02LRLRL p w left
  · exact areaR02LRLRR p w right
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRL 5 hit with left | right
  · exact areaR02LRLL p w left
  · exact areaR02LRLR p w right
theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 0 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (382,14559,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (382,14570,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (382,14772,2,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (382,14772,5,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (382,14773,3,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit
theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : stationaryView.lookup (382,14773,6,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (382,14773,7,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (382,15118,1,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (382,15118,7,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (382,15257,2,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12LLLL : EfficientHigh.check ruleR12LLLL boxR12LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR12LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLL boxR12LLLL).symm.trans geometryR12LLLL) hit
theorem geometryR12LLLR : EfficientHigh.check ruleR12LLLR boxR12LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR12LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLR boxR12LLLR).symm.trans geometryR12LLLR) hit
theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLL 4 hit with left | right
  · exact areaR12LLLL p w left
  · exact areaR12LLLR p w right
theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit
theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right
theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit
theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right
theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right
theorem source_R12 : tailAdaptiveView.lookup (382,15436,0,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_tailAdaptiveView 0 rfl
end FifthStrict.CloudMiddle.LateFirstP0382B008
