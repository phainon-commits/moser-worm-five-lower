import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0894B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def boxR00L : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 7 true (.side 2 true) (.cut 1 6 true (.side 7 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done
def boxR01 : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def boxR01L : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(0,5439393586742556),(0,4305441243766194),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done
def boxR02 : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def boxR02L : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 3, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR03 : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def boxR03L : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(0,4305441243766194),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done
def boxR04 : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def boxR04L : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR04R : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 3, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR05 : Box := [(4716158501352293,9432317002704587),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def boxR05L : Box := [(4716158501352293,9432317002704587),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done
def boxR05R : Box := [(4716158501352293,9432317002704587),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done
def boxR06 : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def boxR06L : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 3, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done
def boxR06R : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 3, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done
def boxR07 : Box := [(4716158501352293,9432317002704587),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]
def boxR07L : Box := [(4716158501352293,9432317002704587),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]
def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR07R : Box := [(4716158501352293,9432317002704587),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]
def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done
def boxR08 : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]
def boxR08L : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]
def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR08R : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]
def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 1, 11, 8, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done
def boxR09 : Box := [(0,9432317002704587),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(6458161865649291,8610882487532388)]
def boxR09L : Box := [(0,9432317002704587),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(6458161865649291,8610882487532388)]
def boxR09LL : Box := [(0,9432317002704587),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(6458161865649291,8610882487532388)]
def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 3, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done
def boxR09LR : Box := [(0,9432317002704587),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(6458161865649291,8610882487532388)]
def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR09R : Box := [(0,9432317002704587),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(6458161865649291,8610882487532388)]
def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 8, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)
def boxR10 : Box := [(0,9432317002704587),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(6458161865649291,8610882487532388)]
def boxR10L : Box := [(0,9432317002704587),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(6458161865649291,8610882487532388)]
def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done
def boxR10R : Box := [(0,9432317002704587),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(6458161865649291,8610882487532388)]
def boxR10RL : Box := [(0,9432317002704587),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(6458161865649291,8610882487532388)]
def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR10RR : Box := [(0,9432317002704587),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(6458161865649291,8610882487532388)]
def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 8, 4]⟩,.terminal⟩] .done
def boxR11 : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(10878787173485113,13598483966856391),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def boxR11L : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(10878787173485113,13598483966856391),(0,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 11, 4, 8, 5, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (2,1) (.branch (0,3) .done (.branch (0,1) .done (.branch (2,0) .done .done))) .done) .done))
def boxR11R : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(10878787173485113,13598483966856391),(0,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR12 : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def boxR12L : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def boxR12LL : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 5, 12]⟩,(.rotate 2 .terminal)⟩] .done
def boxR12LR : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩] .done
def boxR12R : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR13 : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def boxR13L : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR13R : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR14 : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]
def boxR14L : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]
def ruleR14L : FullHigh.Rule := .corner [⟨⟨26423940301654784,[6, 10, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨42985889403614976,[0, 6, 10, 11, 8]⟩,.terminal⟩,⟨⟨2647764332658176,[6, 10, 11, 8, 5, 0]⟩,.terminal⟩] .done
def boxR14R : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(10878787173485113,16318180760227669),(0,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]
def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 3, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR15 : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]
def boxR15L : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]
def ruleR15L : FullHigh.Rule := .corner [⟨⟨26423940301654784,[6, 10, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨42985889403614976,[0, 6, 10, 11, 8]⟩,.terminal⟩,⟨⟨2647764332658176,[6, 10, 11, 8, 5, 0]⟩,.terminal⟩] .done
def boxR15R : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]
def boxR15RL : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]
def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR15RR : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]
def boxR15RRL : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]
def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 3, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR15RRR : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(0,3537118876014220),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]
def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04L,boxR04L),(ruleR04R,boxR04R),(ruleR05L,boxR05L),(ruleR05R,boxR05R),(ruleR06L,boxR06L),(ruleR06R,boxR06R),(ruleR07L,boxR07L),(ruleR07R,boxR07R),(ruleR08L,boxR08L),(ruleR08R,boxR08R),(ruleR09LL,boxR09LL),(ruleR09LR,boxR09LR),(ruleR09R,boxR09R),(ruleR10L,boxR10L),(ruleR10RL,boxR10RL),(ruleR10RR,boxR10RR),(ruleR11L,boxR11L),(ruleR11R,boxR11R),(ruleR12LL,boxR12LL),(ruleR12LR,boxR12LR),(ruleR12R,boxR12R),(ruleR13L,boxR13L),(ruleR13R,boxR13R),(ruleR14L,boxR14L),(ruleR14R,boxR14R),(ruleR15L,boxR15L),(ruleR15RL,boxR15RL),(ruleR15RRL,boxR15RRL),(ruleR15RRR,boxR15RRR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((894,196,1,0),boxR00),((894,196,2,0),boxR01),((894,196,3,0),boxR02),((894,206,0,0),boxR03),((894,206,1,0),boxR04),((894,281,0,0),boxR05),((894,281,1,0),boxR06),((894,290,0,0),boxR07),((894,290,1,0),boxR08),((894,476,0,0),boxR09),((894,476,1,0),boxR10),((894,610,0,0),boxR11),((894,610,1,0),boxR12),((894,610,2,0),boxR13),((894,612,0,0),boxR14),((894,612,1,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart hybridView 894 batchLook_hybridView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 894 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (894,196,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (894,196,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (894,196,3,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (894,206,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (894,206,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (894,281,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (894,281,1,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)
theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : hybridView.lookup (894,290,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 7 rfl
theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)
theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : hybridView.lookup (894,290,1,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 8 rfl
theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)
theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right
theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : hybridView.lookup (894,476,0,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 9 rfl
theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)
theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)
theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)
theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right
theorem source_R10 : hybridView.lookup (894,476,1,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 10 rfl
theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)
theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right
theorem source_R11 : hybridView.lookup (894,610,0,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 11 rfl
theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)
theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)
theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right
theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right
theorem source_R12 : hybridView.lookup (894,610,1,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 12 rfl
theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)
theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right
theorem source_R13 : hybridView.lookup (894,610,2,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 13 rfl
theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := CloudMiddle.rule_of_checkRules batchRulesOK 31 rfl
theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)
theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := CloudMiddle.rule_of_checkRules batchRulesOK 32 rfl
theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right
theorem source_R14 : hybridView.lookup (894,612,0,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 14 rfl
theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := CloudMiddle.rule_of_checkRules batchRulesOK 33 rfl
theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)
theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 34 rfl
theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)
theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 35 rfl
theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)
theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 36 rfl
theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)
theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 4 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right
theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right
theorem source_R15 : hybridView.lookup (894,612,1,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 15 rfl
end FifthStrict.CloudMiddle.Native3P0894B000
