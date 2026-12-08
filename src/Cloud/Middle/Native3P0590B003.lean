import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0590B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(0,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR00L : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR00LL : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR00LR : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨13543963906626304,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨51808567234136320,[0, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨6705062897165312,[0, 7, 1, 5, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR00RL : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨13543963906626304,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨51808567234136320,[0, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨6705062897165312,[0, 7, 1, 5, 4]⟩,.terminal⟩] .done
def boxR00RR : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR00RRL : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]
def boxR00RRR : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(14148475504056880,28296951008113761),(0,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR01L : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR01LL : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 4]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨13543963906626304,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨51808567234136320,[0, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨6705062897165312,[0, 7, 1, 5, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR01RL : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨13543963906626304,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨51808567234136320,[0, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨6705062897165312,[0, 7, 1, 5, 4]⟩,.terminal⟩] .done
def boxR01RR : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 4, 5, 6]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done
def boxR02 : Box := [(16506554754733027,18864634005409174),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-1359848396685640,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]
def boxR02L : Box := [(16506554754733027,18864634005409174),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-1359848396685640,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]
def boxR02LL : Box := [(16506554754733027,18864634005409174),(261746796825052290,265283915701066510),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-1359848396685640,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]
def boxR02LLL : Box := [(16506554754733027,18864634005409174),(261746796825052290,265283915701066510),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-1359848396685640,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]
def boxR02LLR : Box := [(16506554754733027,18864634005409174),(261746796825052290,265283915701066510),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(-1359848396685640,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]
def boxR02LR : Box := [(16506554754733027,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-1359848396685640,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]
def boxR02LRL : Box := [(16506554754733027,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-1359848396685640,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]
def boxR02LRR : Box := [(16506554754733027,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(-1359848396685640,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]
def boxR02R : Box := [(16506554754733027,18864634005409174),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-1359848396685640,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR03 : Box := [(0,18864634005409174),(265283915701066510,268821034577080730),(0,14148475504056880),(0,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR03L : Box := [(0,18864634005409174),(265283915701066510,268821034577080730),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR03LL : Box := [(0,18864634005409174),(265283915701066510,268821034577080730),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]
def boxR03LLL : Box := [(0,9432317002704587),(265283915701066510,268821034577080730),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]
def boxR03LLR : Box := [(9432317002704587,18864634005409174),(265283915701066510,268821034577080730),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]
def boxR03LR : Box := [(0,18864634005409174),(265283915701066510,268821034577080730),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(0,18864634005409174),(265283915701066510,268821034577080730),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR03RL : Box := [(0,18864634005409174),(265283915701066510,268821034577080730),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]
def boxR03RLL : Box := [(0,9432317002704587),(265283915701066510,268821034577080730),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]
def boxR03RLR : Box := [(9432317002704587,18864634005409174),(265283915701066510,268821034577080730),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]
def boxR03RR : Box := [(0,18864634005409174),(265283915701066510,268821034577080730),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)
def boxR04 : Box := [(0,18864634005409174),(265283915701066510,268821034577080730),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR04L : Box := [(0,18864634005409174),(265283915701066510,268821034577080730),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR04LL : Box := [(0,18864634005409174),(265283915701066510,268821034577080730),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]
def boxR04LLL : Box := [(0,9432317002704587),(265283915701066510,268821034577080730),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]
def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR04LLR : Box := [(9432317002704587,18864634005409174),(265283915701066510,268821034577080730),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]
def boxR04LR : Box := [(0,18864634005409174),(265283915701066510,268821034577080730),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR04R : Box := [(0,18864634005409174),(265283915701066510,268821034577080730),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 4, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(9432317002704587,18864634005409174),(240524083568966969,254672559073023850),(0,28296951008113761),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]
def boxR05L : Box := [(9432317002704587,18864634005409174),(240524083568966969,254672559073023850),(0,28296951008113761),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR05LL : Box := [(9432317002704587,18864634005409174),(240524083568966969,254672559073023850),(0,14148475504056880),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR05LLL : Box := [(9432317002704587,18864634005409174),(240524083568966969,254672559073023850),(0,14148475504056880),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR05LLR : Box := [(9432317002704587,18864634005409174),(240524083568966969,254672559073023850),(0,14148475504056880),(0,10878787173485113),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨57381057198444288,[0, 7, 8, 1, 4]⟩,.terminal⟩,⟨⟨14676536839483648,[0, 7, 1, 4]⟩,.terminal⟩] .done
def boxR05LR : Box := [(9432317002704587,18864634005409174),(240524083568966969,254672559073023850),(14148475504056880,28296951008113761),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 4, 6, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (1,0) .done (.branch (2,3) (.branch (0,0) (.branch (1,1) .done (.branch (0,1) .done .done)) .done) .done)) .done)
def boxR05R : Box := [(9432317002704587,18864634005409174),(240524083568966969,254672559073023850),(0,28296951008113761),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(6458161865649291,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LR,boxR00LR),(ruleR00RL,boxR00RL),(ruleR00RRR,boxR00RRR),(ruleR01LL,boxR01LL),(ruleR01LR,boxR01LR),(ruleR01RL,boxR01RL),(ruleR01RR,boxR01RR),(ruleR02R,boxR02R),(ruleR03LR,boxR03LR),(ruleR03RR,boxR03RR),(ruleR04LLL,boxR04LLL),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R),(ruleR05LLR,boxR05LLR),(ruleR05LR,boxR05LR),(ruleR05R,boxR05R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((590,130,1,0),boxR00),((590,130,3,0),boxR01),((590,137,0,0),boxR02),((590,150,0,0),boxR03),((590,153,0,0),boxR04),((590,175,0,0),boxR05)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((590,130,0,0),boxR00RRL),((590,137,0,0),boxR02LLL),((590,137,1,0),boxR02LLR),((590,137,2,0),boxR02LRL),((590,137,3,0),boxR02LRR),((590,150,0,0),boxR03LLL),((590,150,1,0),boxR03LLR),((590,150,2,0),boxR03RLL),((590,150,3,0),boxR03RLR),((590,153,0,0),boxR04LLR),((590,175,0,0),boxR05LLL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 590 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 590 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 590 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 590 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem exactR00RRL : native3View.lookup (590,130,0,0) = some boxR00RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,130,0,0),boxR00RRL,exactR00RRL,hit⟩
theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (590,130,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (590,130,3,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem exactR02LLL : native3View.lookup (590,137,0,0) = some boxR02LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,137,0,0),boxR02LLL,exactR02LLL,hit⟩
theorem exactR02LLR : native3View.lookup (590,137,1,0) = some boxR02LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,137,1,0),boxR02LLR,exactR02LLR,hit⟩
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem exactR02LRL : native3View.lookup (590,137,2,0) = some boxR02LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,137,2,0),boxR02LRL,exactR02LRL,hit⟩
theorem exactR02LRR : native3View.lookup (590,137,3,0) = some boxR02LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,137,3,0),boxR02LRR,exactR02LRR,hit⟩
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (590,137,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem exactR03LLL : native3View.lookup (590,150,0,0) = some boxR03LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,150,0,0),boxR03LLL,exactR03LLL,hit⟩
theorem exactR03LLR : native3View.lookup (590,150,1,0) = some boxR03LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,150,1,0),boxR03LLR,exactR03LLR,hit⟩
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 0 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem exactR03RLL : native3View.lookup (590,150,2,0) = some boxR03RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 7 rfl
theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,150,2,0),boxR03RLL,exactR03RLL,hit⟩
theorem exactR03RLR : native3View.lookup (590,150,3,0) = some boxR03RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 8 rfl
theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,150,3,0),boxR03RLR,exactR03RLR,hit⟩
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 0 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (590,150,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)
theorem exactR04LLR : native3View.lookup (590,153,0,0) = some boxR04LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 9 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,153,0,0),boxR04LLR,exactR04LLR,hit⟩
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 0 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (590,153,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem exactR05LLL : native3View.lookup (590,175,0,0) = some boxR05LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 10 rfl
theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,175,0,0),boxR05LLL,exactR05LLL,hit⟩
theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right
theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (590,175,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
end FifthStrict.CloudMiddle.Native3P0590B003
