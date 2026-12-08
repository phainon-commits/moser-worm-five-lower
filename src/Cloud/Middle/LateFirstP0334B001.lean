import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0334B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]
def boxR00L : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]
def boxR00LL : Box := [(14148475504056880,15327515129394953),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨7477715421728768,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨14242938226077952,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨32104391759511296,[3, 1, 4, 7, 0, 9, 2]⟩,.terminal⟩,⟨⟨18232548630609920,[3, 1, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done
def boxR00LR : Box := [(15327515129394953,16506554754733027),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨20187749936432640,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨3159665931541248,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨27414435108874752,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨21295743061079296,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR00R : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01 : Box := [(14148475504056880,15327515129394953),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,5779355685913965),(3767261088295419,4305441243766194),(-169981049585705,0),(4305441243766194,5381801554707742),(-1359848396685640,0),(0,2152720621883097)]
def boxR01L : Box := [(14148475504056880,15327515129394953),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,5609374636328260),(3767261088295419,4305441243766194),(-169981049585705,0),(4305441243766194,5381801554707742),(-1359848396685640,0),(0,2152720621883097)]
def boxR01LL : Box := [(14148475504056880,14737995316725916),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,5609374636328260),(3767261088295419,4305441243766194),(-169981049585705,0),(4305441243766194,5381801554707742),(-1359848396685640,0),(0,2152720621883097)]
def boxR01LLL : Box := [(14148475504056880,14737995316725916),(130873398412526144,132641957850533254),(7074237752028440,10611356628042660),(5439393586742556,5609374636328260),(3767261088295419,4305441243766194),(-169981049585705,0),(4305441243766194,5381801554707742),(-1359848396685640,0),(0,2152720621883097)]
def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done
def boxR01LLR : Box := [(14148475504056880,14737995316725916),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,5609374636328260),(3767261088295419,4305441243766194),(-169981049585705,0),(4305441243766194,5381801554707742),(-1359848396685640,0),(0,2152720621883097)]
def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR01LR : Box := [(14737995316725916,15327515129394953),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,5609374636328260),(3767261088295419,4305441243766194),(-169981049585705,0),(4305441243766194,5381801554707742),(-1359848396685640,0),(0,2152720621883097)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)
def boxR01R : Box := [(14148475504056880,15327515129394953),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(5609374636328260,5779355685913965),(3767261088295419,4305441243766194),(-169981049585705,0),(4305441243766194,5381801554707742),(-1359848396685640,0),(0,2152720621883097)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨3872015883861760,[4, 0, 8, 2, 5, 1]⟩,.terminal⟩,⟨⟨55673033845503232,[1, 4, 7, 0, 8, 2]⟩,.terminal⟩,⟨⟨12512544308562944,[4, 0, 8, 2, 3, 1]⟩,.terminal⟩] .done
def boxR02 : Box := [(0,4716158501352293),(118493482346476374,120262041784483484),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR02L : Box := [(0,4716158501352293),(118493482346476374,120262041784483484),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 5, 1, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(0,4716158501352293),(118493482346476374,120262041784483484),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR02RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done
def boxR02RR : Box := [(2358079250676146,4716158501352293),(118493482346476374,120262041784483484),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 5, 1, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR03L : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 5, 1, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨18150912157293312,[7, 0, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨21971099106637568,[7, 0, 2, 5, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨31935582773997056,[7, 0, 9, 2, 5, 3, 1, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,.terminal⟩] .done
def boxR05 : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(1031658661904179,4305441243766194)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(945010846225451,4305441243766194)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,9721449258939682),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(1144366827042664,2152720621883097)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 7]⟩,.terminal⟩] .done
def boxR08 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(12379916066049770,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2638088325531593,4305441243766194)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(2358079250676146,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(0,679924198342819),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR09L : Box := [(2358079250676146,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(0,679924198342819),(10763603109415485,11032693187150872),(-4759469388399738,-4079545190056918),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR09LL : Box := [(2358079250676146,4716158501352293),(116724922908469264,118493482346476374),(7074237752028440,10611356628042660),(0,679924198342819),(10763603109415485,11032693187150872),(-4759469388399738,-4079545190056918),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR09LL : FullHigh.Rule := .corner [⟨⟨35688121274850816,[0, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨36369472763077120,[0, 1, 4, 7]⟩,.terminal⟩] .done
def boxR09LR : Box := [(2358079250676146,4716158501352293),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(0,679924198342819),(10763603109415485,11032693187150872),(-4759469388399738,-4079545190056918),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR09LR : FullHigh.Rule := .corner [⟨⟨33782860185848832,[0, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨29911300157801728,[0, 1, 4, 7, 12]⟩,.terminal⟩,⟨⟨8363433694277376,[0, 9, 1, 4, 7]⟩,.terminal⟩] .done
def boxR09R : Box := [(2358079250676146,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(0,679924198342819),(11032693187150872,11301783264886259),(-4759469388399738,-4079545190056918),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR09R : FullHigh.Rule := .corner [⟨⟨35688121274850816,[0, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨36369472763077120,[0, 1, 4, 7]⟩,.terminal⟩] .done
def boxR10 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2505789862302017,4305441243766194)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨54813140876372736,[0, 9, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨10658595236517376,[7, 0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨6585857925037824,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩] (.branch (2,3) (.branch (1,1) .done .done) .done)
def boxR11 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2505224210188819,4305441243766194)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR12 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(0,5439393586742556),(10763603109415485,12875501663124216),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(992868617881682,4305441243766194)]
def boxR12L : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(0,5439393586742556),(10763603109415485,12875501663124216),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(992868617881682,4305441243766194)]
def boxR12LL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(0,5439393586742556),(10763603109415485,11819552386269850),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(992868617881682,4305441243766194)]
def boxR12LLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(0,5439393586742556),(10763603109415485,11291577747842667),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(992868617881682,4305441243766194)]
def boxR12LLLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(0,5439393586742556),(10763603109415485,11291577747842667),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(992868617881682,4305441243766194)]
def ruleR12LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR12LLLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(0,5439393586742556),(10763603109415485,11291577747842667),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(992868617881682,4305441243766194)]
def ruleR12LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR12LLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(0,5439393586742556),(11291577747842667,11819552386269850),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(992868617881682,4305441243766194)]
def boxR12LLRL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(0,5439393586742556),(11291577747842667,11819552386269850),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(992868617881682,4305441243766194)]
def ruleR12LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR12LLRR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(0,5439393586742556),(11291577747842667,11819552386269850),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(992868617881682,4305441243766194)]
def ruleR12LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR12LR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(0,5439393586742556),(11819552386269850,12875501663124216),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(992868617881682,4305441243766194)]
def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR12R : Box := [(17685594380071100,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(0,5439393586742556),(10763603109415485,12875501663124216),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(992868617881682,4305441243766194)]
def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR13 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(0,5070615070247428),(8610882487532388,11214138172106048),(-5439393586742557,-2719696793371279),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7, 12, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)
def boxR14 : Box := [(14148475504056880,16506554754733027),(141484755040568805,142369034759572360),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(1020249062464214,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done
def boxR15 : Box := [(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(0,7074237752028440),(0,2719696793371278),(2690900777353871,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,3327048996526732)]
def boxR15L : Box := [(16506554754733027,17096074567402063),(141484755040568805,148558992792597245),(0,7074237752028440),(0,2719696793371278),(2690900777353871,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,3327048996526732)]
def boxR15LL : Box := [(16506554754733027,17096074567402063),(141484755040568805,148558992792597245),(0,7074237752028440),(0,2719696793371278),(2690900777353871,2959990855089258),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,3327048996526732)]
def boxR15LLL : Box := [(16506554754733027,17096074567402063),(141484755040568805,148558992792597245),(0,7074237752028440),(0,2719696793371278),(2690900777353871,2959990855089258),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,1663524498263366)]
def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR15LLR : Box := [(16506554754733027,17096074567402063),(141484755040568805,148558992792597245),(0,7074237752028440),(0,2719696793371278),(2690900777353871,2959990855089258),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(1663524498263366,3327048996526732)]
def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4, 12]⟩,.terminal⟩] .done
def boxR15LR : Box := [(16506554754733027,17096074567402063),(141484755040568805,148558992792597245),(0,7074237752028440),(0,2719696793371278),(2959990855089258,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,3327048996526732)]
def ruleR15LR : FullHigh.Rule := .corner [⟨⟨44814628465109248,[0, 8, 1, 4, 12]⟩,.terminal⟩,⟨⟨27242965572818688,[0, 8, 10, 1, 4]⟩,.terminal⟩] .done
def boxR15R : Box := [(17096074567402063,17685594380071100),(141484755040568805,148558992792597245),(0,7074237752028440),(0,2719696793371278),(2690900777353871,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,3327048996526732)]
def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01LLL,boxR01LLL),(ruleR01LLR,boxR01LLR),(ruleR01LR,boxR01LR),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RR,boxR02RR),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09LL,boxR09LL),(ruleR09LR,boxR09LR),(ruleR09R,boxR09R),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12LLLL,boxR12LLLL),(ruleR12LLLR,boxR12LLLR),(ruleR12LLRL,boxR12LLRL),(ruleR12LLRR,boxR12LLRR),(ruleR12LR,boxR12LR),(ruleR12R,boxR12R),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15LLL,boxR15LLL),(ruleR15LLR,boxR15LLR),(ruleR15LR,boxR15LR),(ruleR15R,boxR15R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((334,626,1,0),boxR00),((334,627,0,0),boxR01),((334,843,0,0),boxR02),((334,843,1,0),boxR03),((334,910,7,0),boxR04),((334,1126,14,0),boxR05),((334,1126,16,0),boxR06),((334,1177,3,0),boxR07),((334,1178,0,0),boxR08),((334,1259,0,0),boxR09),((334,1409,3,0),boxR10),((334,1409,4,0),boxR11),((334,1507,4,0),boxR12),((334,1669,5,0),boxR13),((334,1755,0,0),boxR14),((334,1756,0,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 334 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 334 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 0 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (334,626,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit
theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (334,627,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (334,843,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (334,843,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (334,910,7,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (334,1126,14,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (334,1126,16,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (334,1177,3,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (334,1178,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit
theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right
theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : stationaryView.lookup (334,1259,0,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (334,1409,3,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (334,1409,4,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12LLLL : EfficientHigh.check ruleR12LLLL boxR12LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR12LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLL boxR12LLLL).symm.trans geometryR12LLLL) hit
theorem geometryR12LLLR : EfficientHigh.check ruleR12LLLR boxR12LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR12LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLR boxR12LLLR).symm.trans geometryR12LLLR) hit
theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLL 7 hit with left | right
  · exact areaR12LLLL p w left
  · exact areaR12LLLR p w right
theorem geometryR12LLRL : EfficientHigh.check ruleR12LLRL boxR12LLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR12LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRL boxR12LLRL).symm.trans geometryR12LLRL) hit
theorem geometryR12LLRR : EfficientHigh.check ruleR12LLRR boxR12LLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR12LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRR boxR12LLRR).symm.trans geometryR12LLRR) hit
theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLR 7 hit with left | right
  · exact areaR12LLRL p w left
  · exact areaR12LLRR p w right
theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 4 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right
theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit
theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right
theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right
theorem source_R12 : stationaryView.lookup (334,1507,4,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (334,1669,5,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (334,1755,0,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit
theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 31 rfl
theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit
theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right
theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 32 rfl
theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit
theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right
theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := CloudMiddle.rule_of_checkRules batchRulesOK 33 rfl
theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right
theorem source_R15 : stationaryView.lookup (334,1756,0,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0334B001
