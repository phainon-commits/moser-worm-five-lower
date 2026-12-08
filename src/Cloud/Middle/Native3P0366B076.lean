import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B076
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(155633230544625685,162707468296654125),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-1359848396685640,0),(4305441243766194,8610882487532388)]
def boxR00L : Box := [(0,4716158501352293),(155633230544625685,162707468296654125),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(-1359848396685640,0),(4305441243766194,8610882487532388)]
def boxR00LL : Box := [(0,4716158501352293),(155633230544625685,162707468296654125),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(-1359848396685640,0),(4305441243766194,8610882487532388)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR00LR : Box := [(0,4716158501352293),(155633230544625685,162707468296654125),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(15069044353181679,17221764975064777),(-1359848396685640,0),(4305441243766194,8610882487532388)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 5, 4, 6, 7, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done
def boxR00R : Box := [(0,4716158501352293),(155633230544625685,162707468296654125),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(-1359848396685640,0),(4305441243766194,8610882487532388)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 5, 6, 4, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done
def boxR01 : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def boxR01L : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def boxR01LL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done
def boxR01LR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 1 3 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR01R : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def boxR01RL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def boxR01RLL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 5, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,0) (.branch (0,1) (.branch (2,0) .done (.branch (1,1) .done .done)) .done) .done)
def boxR01RLR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,.terminal⟩] .done
def boxR01RR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 5, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR02 : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR02L : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR02LL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done
def boxR02LR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR02LRL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02LRR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(15069044353181679,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]
def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR02R : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR02RL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 5, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR02RR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR02RRL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 5, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02RRR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(15069044353181679,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]
def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 5, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (1,0) (.branch (0,3) .done .done) .done))) .done)
def boxR03 : Box := [(0,18864634005409174),(141484755040568805,155633230544625685),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR03L : Box := [(0,18864634005409174),(141484755040568805,155633230544625685),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(0,18864634005409174),(141484755040568805,155633230544625685),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨45044056964189184,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨19419340184987904,[0, 9, 2, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3062784850418688,[4, 12, 0, 2, 1, 3, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4531412038332160,[4, 12, 0, 9, 2, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)
def boxR04 : Box := [(0,18864634005409174),(141484755040568805,155633230544625685),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR04L : Box := [(0,18864634005409174),(141484755040568805,155633230544625685),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4]⟩,.terminal⟩] .done
def boxR04R : Box := [(0,18864634005409174),(141484755040568805,155633230544625685),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨45044056964189184,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨19419340184987904,[0, 9, 2, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3062784850418688,[4, 12, 0, 2, 1, 3, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4531412038332160,[4, 12, 0, 9, 2, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)
def boxR05 : Box := [(0,18864634005409174),(155633230544625685,169781706048682566),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR05L : Box := [(0,18864634005409174),(155633230544625685,169781706048682566),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 5, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(0,18864634005409174),(155633230544625685,169781706048682566),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨45044056964189184,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨19419340184987904,[0, 9, 2, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3062784850418688,[4, 12, 0, 2, 1, 3, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4531412038332160,[4, 12, 0, 9, 2, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)
def boxR06 : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388)]
def boxR06L : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done
def boxR06R : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR06RL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 5, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR06RR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 5, 4]⟩,(.cut 0 2 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388)]
def boxR07L : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done
def boxR07R : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR07RL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 5, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR07RR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 5, 4]⟩,(.cut 0 2 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777)]
def boxR08L : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]
def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done
def boxR08R : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777)]
def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 5, 11, 6, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01LL,boxR01LL),(ruleR01LR,boxR01LR),(ruleR01RLL,boxR01RLL),(ruleR01RLR,boxR01RLR),(ruleR01RR,boxR01RR),(ruleR02LL,boxR02LL),(ruleR02LRL,boxR02LRL),(ruleR02LRR,boxR02LRR),(ruleR02RL,boxR02RL),(ruleR02RRL,boxR02RRL),(ruleR02RRR,boxR02RRR),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04L,boxR04L),(ruleR04R,boxR04R),(ruleR05L,boxR05L),(ruleR05R,boxR05R),(ruleR06L,boxR06L),(ruleR06RL,boxR06RL),(ruleR06RR,boxR06RR),(ruleR07L,boxR07L),(ruleR07RL,boxR07RL),(ruleR07RR,boxR07RR),(ruleR08L,boxR08L),(ruleR08R,boxR08R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((366,11420,0,0),boxR00),((366,11458,0,0),boxR01),((366,11458,1,0),boxR02),((366,11533,0,0),boxR03),((366,11533,1,0),boxR04),((366,11533,2,0),boxR05),((366,11616,0,0),boxR06),((366,11616,1,0),boxR07),((366,11616,2,0),boxR08)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart hybridView 366 batchLook_hybridView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 366 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp batchAll).2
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
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (366,11420,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)
theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)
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
theorem source_R01 : hybridView.lookup (366,11458,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)
theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)
theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)
theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (366,11458,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (366,11533,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (366,11533,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (366,11533,2,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)
theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)
theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (366,11616,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)
theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)
theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : hybridView.lookup (366,11616,1,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 7 rfl
theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)
theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : hybridView.lookup (366,11616,2,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 8 rfl
end FifthStrict.CloudMiddle.Native3P0366B076
