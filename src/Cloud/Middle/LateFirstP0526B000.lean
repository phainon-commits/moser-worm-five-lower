import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0526B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(0,14148475504056880),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00L : Box := [(0,4716158501352293),(261746796825052290,268821034577080730),(0,14148475504056880),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00LL : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(0,14148475504056880),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR00LR : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,14148475504056880),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00LRL : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,14148475504056880),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR00LRR : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,14148475504056880),(-1359848396685640,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00LRRL : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,14148475504056880),(-1359848396685640,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR00LRRL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR00LRRR : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,14148475504056880),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00LRRRL : Box := [(0,2358079250676146),(265283915701066510,268821034577080730),(0,14148475504056880),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00LRRRLL : Box := [(0,2358079250676146),(265283915701066510,267052475139073620),(0,14148475504056880),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR00LRRRLL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR00LRRRLR : Box := [(0,2358079250676146),(267052475139073620,268821034577080730),(0,14148475504056880),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00LRRRLRL : Box := [(0,2358079250676146),(267052475139073620,268821034577080730),(0,14148475504056880),(-1359848396685640,-679924198342820),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR00LRRRLRL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR00LRRRLRR : Box := [(0,2358079250676146),(267052475139073620,268821034577080730),(0,14148475504056880),(-679924198342820,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00LRRRLRRL : Box := [(0,2358079250676146),(267052475139073620,268821034577080730),(0,14148475504056880),(-679924198342820,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR00LRRRLRRL : FullHigh.Rule := .corner [⟨⟨35504538430904064,[4, 12, 9, 7, 3, 1]⟩,.terminal⟩,⟨⟨26601472312634112,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9951583294389760,[9, 3, 1, 4, 12]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (1,0) .done .done)))
def boxR00LRRRLRRR : Box := [(0,2358079250676146),(267052475139073620,268821034577080730),(0,14148475504056880),(-679924198342820,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR00LRRRLRRRL : Box := [(0,2358079250676146),(267052475139073620,268821034577080730),(0,14148475504056880),(-679924198342820,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR00LRRRLRRRL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR00LRRRLRRRR : Box := [(0,2358079250676146),(267052475139073620,268821034577080730),(0,14148475504056880),(-679924198342820,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR00LRRRLRRRRL : Box := [(0,2358079250676146),(267052475139073620,268821034577080730),(0,14148475504056880),(-679924198342820,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR00LRRRLRRRRL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR00LRRRLRRRRR : Box := [(0,2358079250676146),(267052475139073620,268821034577080730),(0,14148475504056880),(-679924198342820,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR00LRRRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4]⟩,.terminal⟩] .done
def boxR00LRRRR : Box := [(2358079250676146,4716158501352293),(265283915701066510,268821034577080730),(0,14148475504056880),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR00LRRRR : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(4716158501352293,9432317002704587),(261746796825052290,268821034577080730),(0,14148475504056880),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01 : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR01L : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR01RL : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(-5439393586742557,-2719696793371279),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RR : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR01RRL : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR01RRLL : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR01RRLL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RRLR : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR01RRLRL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR01RRLRL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RRLRR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(14148475504056880,28296951008113761),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR01RRLRRL : Box := [(0,4716158501352293),(261746796825052290,268821034577080730),(14148475504056880,28296951008113761),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR01RRLRRLL : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(14148475504056880,28296951008113761),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR01RRLRRLL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RRLRRLR : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(14148475504056880,28296951008113761),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR01RRLRRLRL : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(14148475504056880,28296951008113761),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR01RRLRRLRLL : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(14148475504056880,28296951008113761),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR01RRLRRLRLL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RRLRRLRLR : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(14148475504056880,28296951008113761),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR01RRLRRLRLRL : Box := [(0,2358079250676146),(265283915701066510,268821034577080730),(14148475504056880,28296951008113761),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR01RRLRRLRLRLL : Box := [(0,2358079250676146),(265283915701066510,267052475139073620),(14148475504056880,28296951008113761),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR01RRLRRLRLRLL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RRLRRLRLRLR : Box := [(0,2358079250676146),(267052475139073620,268821034577080730),(14148475504056880,28296951008113761),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR01RRLRRLRLRLRL : Box := [(0,2358079250676146),(267052475139073620,268821034577080730),(14148475504056880,28296951008113761),(-1359848396685640,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR01RRLRRLRLRLRL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RRLRRLRLRLRR : Box := [(0,2358079250676146),(267052475139073620,268821034577080730),(14148475504056880,28296951008113761),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR01RRLRRLRLRLRRL : Box := [(0,2358079250676146),(267052475139073620,268821034577080730),(14148475504056880,28296951008113761),(-1359848396685640,-679924198342820),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR01RRLRRLRLRLRRL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RRLRRLRLRLRRR : Box := [(0,2358079250676146),(267052475139073620,268821034577080730),(14148475504056880,28296951008113761),(-679924198342820,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR01RRLRRLRLRLRRRL : Box := [(0,2358079250676146),(267052475139073620,268821034577080730),(14148475504056880,28296951008113761),(-679924198342820,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR01RRLRRLRLRLRRRL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RRLRRLRLRLRRRR : Box := [(0,2358079250676146),(267052475139073620,268821034577080730),(14148475504056880,28296951008113761),(-679924198342820,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR01RRLRRLRLRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done
def boxR01RRLRRLRLRR : Box := [(2358079250676146,4716158501352293),(265283915701066510,268821034577080730),(14148475504056880,28296951008113761),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR01RRLRRLRLRR : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RRLRRLRR : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(14148475504056880,28296951008113761),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR01RRLRRLRRL : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(14148475504056880,28296951008113761),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01RRLRRLRRL : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RRLRRLRRR : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(14148475504056880,28296951008113761),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR01RRLRRLRRRL : Box := [(0,2358079250676146),(265283915701066510,268821034577080730),(14148475504056880,28296951008113761),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01RRLRRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (0,1) (.branch (2,1) .done .done) .done) .done))
def boxR01RRLRRLRRRR : Box := [(2358079250676146,4716158501352293),(265283915701066510,268821034577080730),(14148475504056880,28296951008113761),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01RRLRRLRRRR : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RRLRRR : Box := [(4716158501352293,9432317002704587),(261746796825052290,268821034577080730),(14148475504056880,28296951008113761),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR01RRLRRR : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RRR : Box := [(9432317002704587,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LRL,boxR00LRL),(ruleR00LRRL,boxR00LRRL),(ruleR00LRRRLL,boxR00LRRRLL),(ruleR00LRRRLRL,boxR00LRRRLRL),(ruleR00LRRRLRRL,boxR00LRRRLRRL),(ruleR00LRRRLRRRL,boxR00LRRRLRRRL),(ruleR00LRRRLRRRRL,boxR00LRRRLRRRRL),(ruleR00LRRRLRRRRR,boxR00LRRRLRRRRR),(ruleR00LRRRR,boxR00LRRRR),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RRLL,boxR01RRLL),(ruleR01RRLRL,boxR01RRLRL),(ruleR01RRLRRLL,boxR01RRLRRLL),(ruleR01RRLRRLRLL,boxR01RRLRRLRLL),(ruleR01RRLRRLRLRLL,boxR01RRLRRLRLRLL),(ruleR01RRLRRLRLRLRL,boxR01RRLRRLRLRLRL),(ruleR01RRLRRLRLRLRRL,boxR01RRLRRLRLRLRRL),(ruleR01RRLRRLRLRLRRRL,boxR01RRLRRLRLRLRRRL),(ruleR01RRLRRLRLRLRRRR,boxR01RRLRRLRLRLRRRR),(ruleR01RRLRRLRLRR,boxR01RRLRRLRLRR),(ruleR01RRLRRLRRL,boxR01RRLRRLRRL),(ruleR01RRLRRLRRRL,boxR01RRLRRLRRRL),(ruleR01RRLRRLRRRR,boxR01RRLRRLRRRR),(ruleR01RRLRRR,boxR01RRLRRR),(ruleR01RRR,boxR01RRR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((526,35,0,0),boxR00),((526,35,1,0),boxR01)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 526 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 526 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit
theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit
theorem geometryR00LRRL : EfficientHigh.check ruleR00LRRL boxR00LRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRL boxR00LRRL).symm.trans geometryR00LRRL) hit
theorem geometryR00LRRRLL : EfficientHigh.check ruleR00LRRRLL boxR00LRRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00LRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRRLL boxR00LRRRLL).symm.trans geometryR00LRRRLL) hit
theorem geometryR00LRRRLRL : EfficientHigh.check ruleR00LRRRLRL boxR00LRRRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00LRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRRLRL boxR00LRRRLRL).symm.trans geometryR00LRRRLRL) hit
theorem geometryR00LRRRLRRL : EfficientHigh.check ruleR00LRRRLRRL boxR00LRRRLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR00LRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRRLRRL boxR00LRRRLRRL).symm.trans geometryR00LRRRLRRL) hit
theorem geometryR00LRRRLRRRL : EfficientHigh.check ruleR00LRRRLRRRL boxR00LRRRLRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR00LRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRRLRRRL boxR00LRRRLRRRL).symm.trans geometryR00LRRRLRRRL) hit
theorem geometryR00LRRRLRRRRL : EfficientHigh.check ruleR00LRRRLRRRRL boxR00LRRRLRRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR00LRRRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRRLRRRRL boxR00LRRRLRRRRL).symm.trans geometryR00LRRRLRRRRL) hit
theorem geometryR00LRRRLRRRRR : EfficientHigh.check ruleR00LRRRLRRRRR boxR00LRRRLRRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR00LRRRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRRLRRRRR boxR00LRRRLRRRRR).symm.trans geometryR00LRRRLRRRRR) hit
theorem areaR00LRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRRLRRRR 4 hit with left | right
  · exact areaR00LRRRLRRRRL p w left
  · exact areaR00LRRRLRRRRR p w right
theorem areaR00LRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRRLRRR 4 hit with left | right
  · exact areaR00LRRRLRRRL p w left
  · exact areaR00LRRRLRRRR p w right
theorem areaR00LRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRRLRR 7 hit with left | right
  · exact areaR00LRRRLRRL p w left
  · exact areaR00LRRRLRRR p w right
theorem areaR00LRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRRLR 3 hit with left | right
  · exact areaR00LRRRLRL p w left
  · exact areaR00LRRRLRR p w right
theorem areaR00LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRRL 1 hit with left | right
  · exact areaR00LRRRLL p w left
  · exact areaR00LRRRLR p w right
theorem geometryR00LRRRR : EfficientHigh.check ruleR00LRRRR boxR00LRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR00LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRRR boxR00LRRRR).symm.trans geometryR00LRRRR) hit
theorem areaR00LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRR 0 hit with left | right
  · exact areaR00LRRRL p w left
  · exact areaR00LRRRR p w right
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRR 5 hit with left | right
  · exact areaR00LRRL p w left
  · exact areaR00LRRR p w right
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (526,35,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit
theorem geometryR01RRLL : EfficientHigh.check ruleR01RRLL boxR01RRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR01RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLL boxR01RRLL).symm.trans geometryR01RRLL) hit
theorem geometryR01RRLRL : EfficientHigh.check ruleR01RRLRL boxR01RRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR01RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRL boxR01RRLRL).symm.trans geometryR01RRLRL) hit
theorem geometryR01RRLRRLL : EfficientHigh.check ruleR01RRLRRLL boxR01RRLRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR01RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLL boxR01RRLRRLL).symm.trans geometryR01RRLRRLL) hit
theorem geometryR01RRLRRLRLL : EfficientHigh.check ruleR01RRLRRLRLL boxR01RRLRRLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR01RRLRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLRLL boxR01RRLRRLRLL).symm.trans geometryR01RRLRRLRLL) hit
theorem geometryR01RRLRRLRLRLL : EfficientHigh.check ruleR01RRLRRLRLRLL boxR01RRLRRLRLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR01RRLRRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLRLRLL boxR01RRLRRLRLRLL).symm.trans geometryR01RRLRRLRLRLL) hit
theorem geometryR01RRLRRLRLRLRL : EfficientHigh.check ruleR01RRLRRLRLRLRL boxR01RRLRRLRLRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR01RRLRRLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLRLRLRL boxR01RRLRRLRLRLRL).symm.trans geometryR01RRLRRLRLRLRL) hit
theorem geometryR01RRLRRLRLRLRRL : EfficientHigh.check ruleR01RRLRRLRLRLRRL boxR01RRLRRLRLRLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR01RRLRRLRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLRLRLRRL boxR01RRLRRLRLRLRRL).symm.trans geometryR01RRLRRLRLRLRRL) hit
theorem geometryR01RRLRRLRLRLRRRL : EfficientHigh.check ruleR01RRLRRLRLRLRRRL boxR01RRLRRLRLRLRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR01RRLRRLRLRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRLRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLRLRLRRRL boxR01RRLRRLRLRLRRRL).symm.trans geometryR01RRLRRLRLRLRRRL) hit
theorem geometryR01RRLRRLRLRLRRRR : EfficientHigh.check ruleR01RRLRRLRLRLRRRR boxR01RRLRRLRLRLRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR01RRLRRLRLRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRLRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLRLRLRRRR boxR01RRLRRLRLRLRRRR).symm.trans geometryR01RRLRRLRLRLRRRR) hit
theorem areaR01RRLRRLRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRLRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRLRLRLRRR 4 hit with left | right
  · exact areaR01RRLRRLRLRLRRRL p w left
  · exact areaR01RRLRRLRLRLRRRR p w right
theorem areaR01RRLRRLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRLRLRLRR 3 hit with left | right
  · exact areaR01RRLRRLRLRLRRL p w left
  · exact areaR01RRLRRLRLRLRRR p w right
theorem areaR01RRLRRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRLRLRLR 4 hit with left | right
  · exact areaR01RRLRRLRLRLRL p w left
  · exact areaR01RRLRRLRLRLRR p w right
theorem areaR01RRLRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRLRLRL 1 hit with left | right
  · exact areaR01RRLRRLRLRLL p w left
  · exact areaR01RRLRRLRLRLR p w right
theorem geometryR01RRLRRLRLRR : EfficientHigh.check ruleR01RRLRRLRLRR boxR01RRLRRLRLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR01RRLRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLRLRR boxR01RRLRRLRLRR).symm.trans geometryR01RRLRRLRLRR) hit
theorem areaR01RRLRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRLRLR 0 hit with left | right
  · exact areaR01RRLRRLRLRL p w left
  · exact areaR01RRLRRLRLRR p w right
theorem areaR01RRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRLRL 3 hit with left | right
  · exact areaR01RRLRRLRLL p w left
  · exact areaR01RRLRRLRLR p w right
theorem geometryR01RRLRRLRRL : EfficientHigh.check ruleR01RRLRRLRRL boxR01RRLRRLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR01RRLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLRRL boxR01RRLRRLRRL).symm.trans geometryR01RRLRRLRRL) hit
theorem geometryR01RRLRRLRRRL : EfficientHigh.check ruleR01RRLRRLRRRL boxR01RRLRRLRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR01RRLRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLRRRL boxR01RRLRRLRRRL).symm.trans geometryR01RRLRRLRRRL) hit
theorem geometryR01RRLRRLRRRR : EfficientHigh.check ruleR01RRLRRLRRRR boxR01RRLRRLRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR01RRLRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLRRRR boxR01RRLRRLRRRR).symm.trans geometryR01RRLRRLRRRR) hit
theorem areaR01RRLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRLRRR 0 hit with left | right
  · exact areaR01RRLRRLRRRL p w left
  · exact areaR01RRLRRLRRRR p w right
theorem areaR01RRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRLRR 3 hit with left | right
  · exact areaR01RRLRRLRRL p w left
  · exact areaR01RRLRRLRRR p w right
theorem areaR01RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRLR 7 hit with left | right
  · exact areaR01RRLRRLRL p w left
  · exact areaR01RRLRRLRR p w right
theorem areaR01RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRL 1 hit with left | right
  · exact areaR01RRLRRLL p w left
  · exact areaR01RRLRRLR p w right
theorem geometryR01RRLRRR : EfficientHigh.check ruleR01RRLRRR boxR01RRLRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR01RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRR boxR01RRLRRR).symm.trans geometryR01RRLRRR) hit
theorem areaR01RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRR 0 hit with left | right
  · exact areaR01RRLRRL p w left
  · exact areaR01RRLRRR p w right
theorem areaR01RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLR 1 hit with left | right
  · exact areaR01RRLRL p w left
  · exact areaR01RRLRR p w right
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRL 5 hit with left | right
  · exact areaR01RRLL p w left
  · exact areaR01RRLR p w right
theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 0 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (526,35,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
end FifthStrict.CloudMiddle.LateFirstP0526B000
