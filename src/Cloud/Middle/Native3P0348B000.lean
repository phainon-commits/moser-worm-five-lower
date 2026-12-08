import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0348B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR00L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]
def boxR00LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]
def boxR00LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR00LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]
def boxR00LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]
def boxR00LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]
def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)
def boxR00LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]
def boxR00R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR00RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR00RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR00RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR00RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR00RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR00RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR01 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR01L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]
def boxR01LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]
def boxR01LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]
def boxR01LLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]
def boxR01LR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]
def boxR01LRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]
def boxR01LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]
def boxR01R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR01RL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR01RLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR01RLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR01RR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR02L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR02RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨39770477046070784,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨25009767198438144,[4, 0, 9, 2, 3, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7277349793419008,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) (.branch (0,0) (.branch (2,3) .done (.branch (2,0) .done .done)) .done) .done))
def boxR02RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR02RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]
def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR02RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR03 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]
def boxR03L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done
def boxR03R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]
def boxR03RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]
def boxR03RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]
def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨39770477046070784,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨25009767198438144,[4, 0, 9, 2, 3, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7277349793419008,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) (.branch (0,0) (.branch (2,3) .done (.branch (2,0) .done .done)) .done) .done))
def boxR03RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]
def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR03RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 7]⟩,.terminal⟩] .done
def boxR04 : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(0,14148475504056880),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(-2152720621883098,0)]
def boxR04L : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(0,14148475504056880),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,10878787173485113),(-2152720621883098,0)]
def boxR04LL : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,10878787173485113),(-2152720621883098,0)]
def boxR04LLL : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]
def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨70632761993196800,[0, 9, 10, 1, 4]⟩,.terminal⟩,⟨⟨1424832044731136,[0, 10, 11, 4]⟩,.terminal⟩] .done
def boxR04LLR : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(-2152720621883098,0)]
def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 11, 4]⟩,.terminal⟩] .done
def boxR04LR : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,10878787173485113),(-2152720621883098,0)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 6, 7]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 2 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done .done)
def boxR04R : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(0,14148475504056880),(0,10878787173485113),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,10878787173485113),(-2152720621883098,0)]
def boxR04RL : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,10878787173485113),(-2152720621883098,0)]
def boxR04RLL : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]
def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨70632761993196800,[0, 9, 10, 1, 4]⟩,.terminal⟩,⟨⟨1424832044731136,[0, 10, 11, 4]⟩,.terminal⟩] .done
def boxR04RLR : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(-2152720621883098,0)]
def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 11, 4]⟩,.terminal⟩] .done
def boxR04RR : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,10878787173485113),(-2152720621883098,0)]
def boxR04RRL : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]
def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨70632761993196800,[0, 9, 10, 1, 4]⟩,.terminal⟩,⟨⟨1424832044731136,[0, 10, 11, 4]⟩,.terminal⟩] .done
def boxR04RRR : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(-2152720621883098,0)]
def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 11, 4]⟩,.terminal⟩] .done
def boxR05 : Box := [(0,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(-2152720621883098,0)]
def boxR05L : Box := [(0,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,10878787173485113),(-2152720621883098,0)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 7]⟩,.terminal⟩] .done
def boxR05R : Box := [(0,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,10878787173485113),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,10878787173485113),(-2152720621883098,0)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,1) .done .done) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LRL,boxR00LRL),(ruleR01RR,boxR01RR),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RRL,boxR02RRL),(ruleR03L,boxR03L),(ruleR03RLL,boxR03RLL),(ruleR03RLR,boxR03RLR),(ruleR03RR,boxR03RR),(ruleR04LLL,boxR04LLL),(ruleR04LLR,boxR04LLR),(ruleR04LR,boxR04LR),(ruleR04RLL,boxR04RLL),(ruleR04RLR,boxR04RLR),(ruleR04RRL,boxR04RRL),(ruleR04RRR,boxR04RRR),(ruleR05L,boxR05L),(ruleR05R,boxR05R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((348,26,0,0),boxR00),((348,26,2,0),boxR01),((348,161,0,0),boxR02),((348,161,1,0),boxR03),((348,251,0,0),boxR04),((348,251,1,0),boxR05)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((348,26,0,0),boxR00LLR),((348,26,1,0),boxR00LRR),((348,26,2,0),boxR00RLL),((348,26,3,0),boxR00RLR),((348,26,4,0),boxR00RRL),((348,26,5,0),boxR00RRR),((348,26,6,0),boxR01LLL),((348,26,7,0),boxR01LLR),((348,26,8,0),boxR01LRL),((348,26,9,0),boxR01LRR),((348,26,10,0),boxR01RLL),((348,26,11,0),boxR01RLR),((348,161,0,0),boxR02RRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 348 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 348 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 348 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 348 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)
theorem exactR00LLR : native3View.lookup (348,26,0,0) = some boxR00LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(348,26,0,0),boxR00LLR,exactR00LLR,hit⟩
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)
theorem exactR00LRR : native3View.lookup (348,26,1,0) = some boxR00LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(348,26,1,0),boxR00LRR,exactR00LRR,hit⟩
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem exactR00RLL : native3View.lookup (348,26,2,0) = some boxR00RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(348,26,2,0),boxR00RLL,exactR00RLL,hit⟩
theorem exactR00RLR : native3View.lookup (348,26,3,0) = some boxR00RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(348,26,3,0),boxR00RLR,exactR00RLR,hit⟩
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem exactR00RRL : native3View.lookup (348,26,4,0) = some boxR00RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(348,26,4,0),boxR00RRL,exactR00RRL,hit⟩
theorem exactR00RRR : native3View.lookup (348,26,5,0) = some boxR00RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(348,26,5,0),boxR00RRR,exactR00RRR,hit⟩
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (348,26,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem exactR01LLL : native3View.lookup (348,26,6,0) = some boxR01LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(348,26,6,0),boxR01LLL,exactR01LLL,hit⟩
theorem exactR01LLR : native3View.lookup (348,26,7,0) = some boxR01LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 7 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(348,26,7,0),boxR01LLR,exactR01LLR,hit⟩
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem exactR01LRL : native3View.lookup (348,26,8,0) = some boxR01LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 8 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(348,26,8,0),boxR01LRL,exactR01LRL,hit⟩
theorem exactR01LRR : native3View.lookup (348,26,9,0) = some boxR01LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 9 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(348,26,9,0),boxR01LRR,exactR01LRR,hit⟩
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem exactR01RLL : native3View.lookup (348,26,10,0) = some boxR01RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 10 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(348,26,10,0),boxR01RLL,exactR01RLL,hit⟩
theorem exactR01RLR : native3View.lookup (348,26,11,0) = some boxR01RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 11 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(348,26,11,0),boxR01RLR,exactR01RLR,hit⟩
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (348,26,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)
theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)
theorem exactR02RRR : native3View.lookup (348,161,0,0) = some boxR02RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 12 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(348,161,0,0),boxR02RRR,exactR02RRR,hit⟩
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (348,161,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)
theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (348,161,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)
theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)
theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right
theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)
theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (348,251,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (348,251,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
end FifthStrict.CloudMiddle.Native3P0348B000
