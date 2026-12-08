import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0029B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def boxR00L : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def boxR00LL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,2719696793371278),(-8610882487532389,0)]
def boxR00LLL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,2719696793371278),(-8610882487532389,-4305441243766195)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR00LLR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]
def boxR00LR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 2, 9, 10, 1, 6, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def boxR00RL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,2719696793371278),(-8610882487532389,0)]
def boxR00RLL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,2719696793371278),(-8610882487532389,-4305441243766195)]
def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR00RLR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]
def boxR00RR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 6, 7, 8]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def boxR01L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def boxR01LL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,2719696793371278),(-8610882487532389,0)]
def boxR01LLL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,2719696793371278),(-8610882487532389,-4305441243766195)]
def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR01LLR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]
def boxR01LR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 2, 9, 10, 1, 6, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def boxR01RL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,2719696793371278),(-8610882487532389,0)]
def boxR01RLL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,2719696793371278),(-8610882487532389,-4305441243766195)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR01RLR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]
def boxR01RR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 6, 7]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,2719696793371278),(-8610882487532389,0)]
def boxR02L : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(-8610882487532389,0)]
def boxR02LL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(-8610882487532389,-4305441243766195)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR02LR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]
def boxR02LRL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]
def boxR02LRR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(-8610882487532389,0)]
def boxR02RL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(-8610882487532389,-4305441243766195)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR02RR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]
def boxR02RRL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,0) (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) .done .done))) .done))
def boxR02RRR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,2719696793371278),(-8610882487532389,0)]
def boxR03L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(-8610882487532389,0)]
def boxR03LL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(-8610882487532389,-4305441243766195)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR03LR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]
def boxR03LRL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]
def boxR03LRR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]
def boxR03R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(-8610882487532389,0)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def boxR04L : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def boxR04LL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,2719696793371278),(-8610882487532389,0)]
def boxR04LLL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,2719696793371278),(-8610882487532389,-4305441243766195)]
def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR04LLR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]
def boxR04LR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 6, 7]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR04R : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def boxR04RL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(-8610882487532389,0)]
def boxR04RLL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(-8610882487532389,-4305441243766195)]
def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR04RLR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]
def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 7, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR04RR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 6, 7, 4]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))
def boxR05 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def boxR05L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def boxR05LL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,2719696793371278),(-8610882487532389,0)]
def boxR05LLL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,2719696793371278),(-8610882487532389,-4305441243766195)]
def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR05LLR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]
def boxR05LR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 6, 7]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def boxR05RL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(-8610882487532389,0)]
def boxR05RLL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(-8610882487532389,-4305441243766195)]
def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR05RLR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]
def boxR05RR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(0,2719696793371278),(-8610882487532389,0)]
def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 6, 7, 4]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LR,boxR00LR),(ruleR00RLL,boxR00RLL),(ruleR00RR,boxR00RR),(ruleR01LLL,boxR01LLL),(ruleR01LR,boxR01LR),(ruleR01RLL,boxR01RLL),(ruleR01RR,boxR01RR),(ruleR02LL,boxR02LL),(ruleR02LRR,boxR02LRR),(ruleR02RL,boxR02RL),(ruleR02RRL,boxR02RRL),(ruleR02RRR,boxR02RRR),(ruleR03LL,boxR03LL),(ruleR03R,boxR03R),(ruleR04LLL,boxR04LLL),(ruleR04LR,boxR04LR),(ruleR04RLL,boxR04RLL),(ruleR04RLR,boxR04RLR),(ruleR04RR,boxR04RR),(ruleR05LLL,boxR05LLL),(ruleR05LR,boxR05LR),(ruleR05RLL,boxR05RLL),(ruleR05RR,boxR05RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((29,334,2,0),boxR00),((29,334,3,0),boxR01),((29,334,4,0),boxR02),((29,334,5,0),boxR03),((29,334,6,0),boxR04),((29,334,7,0),boxR05)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((29,334,4,0),boxR00LLR),((29,334,5,0),boxR00RLR),((29,334,6,0),boxR01LLR),((29,334,7,0),boxR01RLR),((29,334,8,0),boxR02LRL),((29,334,9,0),boxR03LRL),((29,334,10,0),boxR03LRR),((29,334,11,0),boxR04LLR),((29,334,12,0),boxR05LLR),((29,334,13,0),boxR05RLR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 29 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 29 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 29 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 29 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)
theorem exactR00LLR : native3View.lookup (29,334,4,0) = some boxR00LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(29,334,4,0),boxR00LLR,exactR00LLR,hit⟩
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)
theorem exactR00RLR : native3View.lookup (29,334,5,0) = some boxR00RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(29,334,5,0),boxR00RLR,exactR00RLR,hit⟩
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (29,334,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)
theorem exactR01LLR : native3View.lookup (29,334,6,0) = some boxR01LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(29,334,6,0),boxR01LLR,exactR01LLR,hit⟩
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)
theorem exactR01RLR : native3View.lookup (29,334,7,0) = some boxR01RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(29,334,7,0),boxR01RLR,exactR01RLR,hit⟩
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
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
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (29,334,3,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem exactR02LRL : native3View.lookup (29,334,8,0) = some boxR02LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(29,334,8,0),boxR02LRL,exactR02LRL,hit⟩
theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 4 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)
theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)
theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 4 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (29,334,4,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem exactR03LRL : native3View.lookup (29,334,9,0) = some boxR03LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(29,334,9,0),boxR03LRL,exactR03LRL,hit⟩
theorem exactR03LRR : native3View.lookup (29,334,10,0) = some boxR03LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(29,334,10,0),boxR03LRR,exactR03LRR,hit⟩
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 4 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (29,334,5,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)
theorem exactR04LLR : native3View.lookup (29,334,11,0) = some boxR04LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 7 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(29,334,11,0),boxR04LLR,exactR04LLR,hit⟩
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)
theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right
theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (29,334,6,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)
theorem exactR05LLR : native3View.lookup (29,334,12,0) = some boxR05LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 8 rfl
theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(29,334,12,0),boxR05LLR,exactR05LLR,hit⟩
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right
theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)
theorem exactR05RLR : native3View.lookup (29,334,13,0) = some boxR05RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 9 rfl
theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(29,334,13,0),boxR05RLR,exactR05RLR,hit⟩
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right
theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (29,334,7,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
end FifthStrict.CloudMiddle.Native3P0029B001
