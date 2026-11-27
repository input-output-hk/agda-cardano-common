{-# OPTIONS --guardedness #-}

-- ChainSync control-only executable; initial defaults match existing replay.
module CategoricalReplay.ChainSync.Main where

open import IO using (Main)
import CategoricalReplay.Cli as Cli
import CategoricalReplay.ChainSync.Report as Report

module Driver = Cli "ChainSyncReplay" 300 Report.report

main : Main
main = Driver.runCli
