import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0286B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8468360492860712),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR00L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8468360492860712),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨52619154384581376,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19438439653346560,[1, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8468360492860712),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR00RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8468360492860712),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR00RLL : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8468360492860712),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨52619154384581376,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19438439653346560,[1, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR00RLR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8468360492860712),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR00RLRL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8468360492860712),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR00RLRLL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8468360492860712),(-16318180760227671,-10878787173485114),(6458161865649291,7534522176590839),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR00RLRLL : FullHigh.Rule := .corner [⟨⟨52619154384581376,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19438439653346560,[1, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR00RLRLR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8468360492860712),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR00RLRLRL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8468360492860712),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR00RLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 0, 2]⟩,.terminal⟩] (.branch (0,1) .done .done)
def boxR00RLRLRR : Box := [(2358079250676146,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8468360492860712),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR00RLRLRR : FullHigh.Rule := .corner [⟨⟨52619154384581376,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19438439653346560,[1, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR00RLRR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8468360492860712),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR00RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7, 0]⟩,(.rotate 3 .terminal)⟩] .done
def boxR00RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8468360492860712),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨52619154384581376,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19438439653346560,[1, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(3767261088295419,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5377797314207056),(0,2770400479704037)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done
def boxR02 : Box := [(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(0,10878787173485113),(0,6139820062101011)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(8072702332061613,8610882487532388),(0,5439393586742556),(0,7191775907093794)]
def boxR03L : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,9149062643003162),(-10878787173485114,-5439393586742557),(8072702332061613,8610882487532388),(0,5439393586742556),(0,7191775907093794)]
def boxR03LL : Box := [(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,9149062643003162),(-10878787173485114,-5439393586742557),(8072702332061613,8610882487532388),(0,5439393586742556),(0,7191775907093794)]
def boxR03LLL : Box := [(14148475504056880,16506554754733027),(134410517288540364,136179076726547474),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,9149062643003162),(-10878787173485114,-5439393586742557),(8072702332061613,8610882487532388),(0,5439393586742556),(0,7191775907093794)]
def boxR03LLLL : Box := [(14148475504056880,16506554754733027),(134410517288540364,136179076726547474),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,9149062643003162),(-10878787173485114,-5439393586742557),(8072702332061613,8610882487532388),(0,5439393586742556),(0,3595887953546897)]
def ruleR03LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR03LLLR : Box := [(14148475504056880,16506554754733027),(134410517288540364,136179076726547474),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,9149062643003162),(-10878787173485114,-5439393586742557),(8072702332061613,8610882487532388),(0,5439393586742556),(3595887953546897,7191775907093794)]
def ruleR03LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4]⟩,.terminal⟩] .done
def boxR03LLR : Box := [(16506554754733027,18864634005409174),(134410517288540364,136179076726547474),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,9149062643003162),(-10878787173485114,-5439393586742557),(8072702332061613,8610882487532388),(0,5439393586742556),(0,7191775907093794)]
def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)
def boxR03LR : Box := [(14148475504056880,18864634005409174),(136179076726547474,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,9149062643003162),(-10878787173485114,-5439393586742557),(8072702332061613,8610882487532388),(0,5439393586742556),(0,7191775907093794)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨49638941319622912,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨22418652718305024,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(9149062643003162,9687242798473936),(-10878787173485114,-5439393586742557),(8072702332061613,8610882487532388),(0,5439393586742556),(0,7191775907093794)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨49638941319622912,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨22418652718305024,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,4782688056566616),(0,3070236451951497)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,5376521894792584),(0,3389236141333345)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(8072702332061613,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2414675916944819)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done
def boxR07 : Box := [(0,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-21335895468388094,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,0),(12916323731298582,15069044353181679),(0,10878787173485113),(0,8610882487532388)]
def boxR07L : Box := [(0,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-21335895468388094,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,0),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def boxR07LL : Box := [(0,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-21335895468388094,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,0),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def boxR07LLL : Box := [(0,18864634005409174),(113187804032455044,116724922908469264),(0,14148475504056880),(-21335895468388094,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,0),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def boxR07LLLL : Box := [(0,18864634005409174),(113187804032455044,116724922908469264),(0,14148475504056880),(-21335895468388094,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def boxR07LLLLL : Box := [(0,18864634005409174),(113187804032455044,116724922908469264),(0,14148475504056880),(-21335895468388094,-16107341320936604),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def ruleR07LLLLL : FullHigh.Rule := .corner [⟨⟨65142892895456768,[6, 4, 7, 0, 5, 1]⟩,.terminal⟩,⟨⟨6914701142471168,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done
def boxR07LLLLR : Box := [(0,18864634005409174),(113187804032455044,116724922908469264),(0,14148475504056880),(-16107341320936604,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def ruleR07LLLLR : FullHigh.Rule := .corner [⟨⟨32491054538308096,[7, 0, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨33178873420442624,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨6387666079177216,[6, 4, 7, 0, 2, 1]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR07LLLR : Box := [(0,18864634005409174),(113187804032455044,116724922908469264),(0,14148475504056880),(-21335895468388094,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def ruleR07LLLR : FullHigh.Rule := .corner [⟨⟨65142892895456768,[6, 4, 7, 0, 5, 1]⟩,.terminal⟩,⟨⟨6914701142471168,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done
def boxR07LLR : Box := [(0,18864634005409174),(116724922908469264,120262041784483484),(0,14148475504056880),(-21335895468388094,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,0),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨32491054538308096,[7, 0, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨33178873420442624,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨6387666079177216,[6, 4, 7, 0, 2, 1]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR07LR : Box := [(0,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-21335895468388094,-10878787173485114),(11839963420357033,12916323731298582),(-10878787173485114,0),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def ruleR07LR : FullHigh.Rule := .corner [⟨⟨32491054538308096,[7, 0, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨33178873420442624,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨6387666079177216,[6, 4, 7, 0, 2, 1]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR07R : Box := [(0,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-21335895468388094,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,0),(13992684042240130,15069044353181679),(0,10878787173485113),(0,8610882487532388)]
def ruleR07R : FullHigh.Rule := .corner [⟨⟨32491054538308096,[7, 0, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨33178873420442624,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨6387666079177216,[6, 4, 7, 0, 2, 1]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(0,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def boxR08L : Box := [(0,18864634005409174),(113187804032455044,116724922908469264),(0,14148475504056880),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def boxR08LL : Box := [(0,18864634005409174),(113187804032455044,116724922908469264),(0,14148475504056880),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def boxR08LLL : Box := [(0,18864634005409174),(113187804032455044,114956363470462154),(0,14148475504056880),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def boxR08LLLL : Box := [(0,18864634005409174),(113187804032455044,114956363470462154),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def boxR08LLLLL : Box := [(0,9432317002704587),(113187804032455044,114956363470462154),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def ruleR08LLLLL : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR08LLLLR : Box := [(9432317002704587,18864634005409174),(113187804032455044,114956363470462154),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def boxR08LLLLRL : Box := [(9432317002704587,18864634005409174),(113187804032455044,114956363470462154),(0,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,13992684042240130),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def boxR08LLLLRLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,114956363470462154),(0,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,13992684042240130),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def ruleR08LLLLRLL : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR08LLLLRLR : Box := [(14148475504056880,18864634005409174),(113187804032455044,114956363470462154),(0,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,13992684042240130),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def ruleR08LLLLRLR : FullHigh.Rule := .corner [⟨⟨58779773509936640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨13277820527991296,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR08LLLLRR : Box := [(9432317002704587,18864634005409174),(113187804032455044,114956363470462154),(0,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,13992684042240130),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def ruleR08LLLLRR : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR08LLLR : Box := [(0,18864634005409174),(113187804032455044,114956363470462154),(0,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,13992684042240130),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def ruleR08LLLR : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR08LLR : Box := [(0,18864634005409174),(114956363470462154,116724922908469264),(0,14148475504056880),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR08LR : Box := [(0,18864634005409174),(113187804032455044,116724922908469264),(0,14148475504056880),(-21757574346970227,-10878787173485114),(13992684042240130,15069044353181679),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def ruleR08LR : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR08R : Box := [(0,18864634005409174),(116724922908469264,120262041784483484),(0,14148475504056880),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(0,8610882487532388)]
def ruleR08R : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RLL,boxR00RLL),(ruleR00RLRLL,boxR00RLRLL),(ruleR00RLRLRL,boxR00RLRLRL),(ruleR00RLRLRR,boxR00RLRLRR),(ruleR00RLRR,boxR00RLRR),(ruleR00RR,boxR00RR),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03LLLL,boxR03LLLL),(ruleR03LLLR,boxR03LLLR),(ruleR03LLR,boxR03LLR),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07LLLLL,boxR07LLLLL),(ruleR07LLLLR,boxR07LLLLR),(ruleR07LLLR,boxR07LLLR),(ruleR07LLR,boxR07LLR),(ruleR07LR,boxR07LR),(ruleR07R,boxR07R),(ruleR08LLLLL,boxR08LLLLL),(ruleR08LLLLRLL,boxR08LLLLRLL),(ruleR08LLLLRLR,boxR08LLLLRLR),(ruleR08LLLLRR,boxR08LLLLRR),(ruleR08LLLR,boxR08LLLR),(ruleR08LLR,boxR08LLR),(ruleR08LR,boxR08LR),(ruleR08R,boxR08R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((286,66,2,0),boxR00),((286,743,0,0),boxR01),((286,1050,0,0),boxR02),((286,1117,0,0),boxR03),((286,1223,0,0),boxR04),((286,1223,1,0),boxR05),((286,1598,0,0),boxR06),((286,2373,1,0),boxR07),((286,2376,0,0),boxR08)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 286 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 286 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit
theorem geometryR00RLRLL : EfficientHigh.check ruleR00RLRLL boxR00RLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLL boxR00RLRLL).symm.trans geometryR00RLRLL) hit
theorem geometryR00RLRLRL : EfficientHigh.check ruleR00RLRLRL boxR00RLRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLRL boxR00RLRLRL).symm.trans geometryR00RLRLRL) hit
theorem geometryR00RLRLRR : EfficientHigh.check ruleR00RLRLRR boxR00RLRLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLRR boxR00RLRLRR).symm.trans geometryR00RLRLRR) hit
theorem areaR00RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLR 0 hit with left | right
  · exact areaR00RLRLRL p w left
  · exact areaR00RLRLRR p w right
theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRL 6 hit with left | right
  · exact areaR00RLRLL p w left
  · exact areaR00RLRLR p w right
theorem geometryR00RLRR : EfficientHigh.check ruleR00RLRR boxR00RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRR boxR00RLRR).symm.trans geometryR00RLRR) hit
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 2 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (286,66,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (286,743,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (286,1050,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03LLLL : EfficientHigh.check ruleR03LLLL boxR03LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLL boxR03LLLL).symm.trans geometryR03LLLL) hit
theorem geometryR03LLLR : EfficientHigh.check ruleR03LLLR boxR03LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLR boxR03LLLR).symm.trans geometryR03LLLR) hit
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLL 8 hit with left | right
  · exact areaR03LLLL p w left
  · exact areaR03LLLR p w right
theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 0 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (286,1117,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (286,1223,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (286,1223,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (286,1598,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07LLLLL : EfficientHigh.check ruleR07LLLLL boxR07LLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR07LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLLL boxR07LLLLL).symm.trans geometryR07LLLLL) hit
theorem geometryR07LLLLR : EfficientHigh.check ruleR07LLLLR boxR07LLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR07LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLLR boxR07LLLLR).symm.trans geometryR07LLLLR) hit
theorem areaR07LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLLL 3 hit with left | right
  · exact areaR07LLLLL p w left
  · exact areaR07LLLLR p w right
theorem geometryR07LLLR : EfficientHigh.check ruleR07LLLR boxR07LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR07LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLR boxR07LLLR).symm.trans geometryR07LLLR) hit
theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLL 5 hit with left | right
  · exact areaR07LLLL p w left
  · exact areaR07LLLR p w right
theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit
theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right
theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right
theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : stationaryView.lookup (286,2373,1,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08LLLLL : EfficientHigh.check ruleR08LLLLL boxR08LLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR08LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLLL boxR08LLLLL).symm.trans geometryR08LLLLL) hit
theorem geometryR08LLLLRLL : EfficientHigh.check ruleR08LLLLRLL boxR08LLLLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR08LLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLLRLL boxR08LLLLRLL).symm.trans geometryR08LLLLRLL) hit
theorem geometryR08LLLLRLR : EfficientHigh.check ruleR08LLLLRLR boxR08LLLLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR08LLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLLRLR boxR08LLLLRLR).symm.trans geometryR08LLLLRLR) hit
theorem areaR08LLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLLLRL 0 hit with left | right
  · exact areaR08LLLLRLL p w left
  · exact areaR08LLLLRLR p w right
theorem geometryR08LLLLRR : EfficientHigh.check ruleR08LLLLRR boxR08LLLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR08LLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLLRR boxR08LLLLRR).symm.trans geometryR08LLLLRR) hit
theorem areaR08LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLLLR 3 hit with left | right
  · exact areaR08LLLLRL p w left
  · exact areaR08LLLLRR p w right
theorem areaR08LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLLL 0 hit with left | right
  · exact areaR08LLLLL p w left
  · exact areaR08LLLLR p w right
theorem geometryR08LLLR : EfficientHigh.check ruleR08LLLR boxR08LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR08LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLR boxR08LLLR).symm.trans geometryR08LLLR) hit
theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLL 3 hit with left | right
  · exact areaR08LLLL p w left
  · exact areaR08LLLR p w right
theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit
theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right
theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right
theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : stationaryView.lookup (286,2376,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
end FifthStrict.CloudMiddle.LateFirstP0286B000
